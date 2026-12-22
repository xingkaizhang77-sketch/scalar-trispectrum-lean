module
public import MWZ.FluxFrequency
/-! Split the exact earlier-end correction before either end is evaluated.
Take the ordinary future finite part on the earlier side, after the later
side has been read. Keep the ordering integral explicit. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Local MWZ.Link
open MWZ.Probe MWZ.FiniteCollapsed

def combine (m : ℝ) (A B : Bool → Block) :=
  ∑ q : Bool, products m (A q) (B (!q)) false

lemma read_right (m : ℝ) (X : Block) {Y : Cutoffs → Block} {B : Block} (h : SideReads Y B m) :
    Reads (fun r => products m X (Y r) false) (products m X B false) := by
  have hu (u : Bool) : Reads
      (fun r => tensor (column 1 m u X) (column 1 m (!u) (Y r)) false)
      (tensor (column 1 m u X) (column 1 m (!u) B) false) := by
    have t (b : Bool) := ((col h (!u) (!b) true).add (col h (!u) (!b) false)).scale
      (column 1 m u X b (!b))
    simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
    exact (t true).add (t false)
  simp only [products,Fintype.sum_bool]
  exact (hu true).add (hu false)

lemma transfer {ι : Type} {f : Filter ι} (m : ℝ) (X : ι → Bool → Block) (A B : Bool → Block)
    (h : ∀ q b u, Tendsto (fun x => X x q b (index m u)) f (𝓝 (A q b (index m u)))) :
    Tendsto (fun x => combine m (X x) B) f (𝓝 (combine m A B)) := by
  simp only [combine,products,tensor,column,Bool.false_eq_true,ite_false]
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun b _ => ?_
  exact ((h q (!b) u).const_mul _).mul_const _

variable (p : Model) (K : Mom)
def divergent (w r : Cutoffs) :=
  combine p.m (fun q => leading p (mag (K 1)) q w.b) (fun q => rawAt r p (K 2) (K 3) q)
def finitePair (w r : Cutoffs) :=
  combine p.m (fun q => fromEnd p (K 0) (K 1) q w) (fun q => fp p (K 2) (K 3) q r)
def openRight (w : Cutoffs) :=
  combine p.m (fun q => fromEnd p (K 0) (K 1) q w) (out p (K 3))

theorem decompose (ord : mag (K 0)+mag (K 1) < mag (K 2)+mag (K 3)) (w r : Cutoffs) :
    earlier p K w r = divergent p K w r + finitePair p K w r := by
  have z : flipAt K = false := by simp [flipAt,not_lt.mpr ord.le]
  simp only [Local.earlier,z,Bool.false_eq_true,ite_false,divergent,finitePair,combine,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fp,sum_right _ _ _ _ (edge_sum p _ _ _ _)]
  simp only [products,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [tensor,column,fromEnd,Pi.sub_apply,ite_false,Bool.false_eq_true,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem read_later (hl : 0 < mag (K 3)) (t : mag (K 2) = mag (K 3)) (v : K 2+K 3=0) (w : Cutoffs) :
    Reads (finitePair p K w) (openRight p K w) := by
  have a (q : Bool) := read_right p.m (fromEnd p (K 0) (K 1) q w)
    (Y := fp p (K 2) (K 3) (!q)) (B := out p (K 3) (!q)) (read_fp p _ _ (!q) hl t v)
  unfold finitePair
  simp only [openRight,combine,Fintype.sum_bool]
  exact (a true).add (a false)

def afterLate (hj : 0 < mag (K 1)) (a : ℝ) :=
  combine p.m (fun q => atStart p hj q a) (out p (K 3))

theorem read_earlier (hj : 0 < mag (K 1)) (h : mag (K 0) = mag (K 1)) {a : ℝ} (ha : a < 0) :
    Tendsto (fun t => if ht : t < 0 then openRight p K (restrictTo a t ha ht) else 0)
      future (𝓝 (afterLate p K hj a)) := by
  let X (t : ℝ) (q : Bool) : Block := fun b v =>
    if ht : t < 0 then fromEnd p (K 0) (K 1) q (restrictTo a t ha ht) b v else 0
  have r := transfer (f := future) p.m X (fun q => atStart p hj q a) (out p (K 3))
    (fun q b u => late p hj q b h ha (v := index p.m u) (by cases u <;> simp [index]))
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [X,dite_eq_left (mem_Iio.mp ht),openRight]

theorem read_past (hj : 0 < mag (K 1)) (hl : 0 < p.l) :
    Tendsto (afterLate p K hj) atBot (𝓝 (total p (K 1) (K 3))) :=
  transfer p.m (fun a q => atStart p hj q a) (residue p (mag (K 1))) (out p (K 3))
    (fun q b u => past p hj q b hl (index p.m u))

theorem vanish_one (hc : p.c = 1) : total p (K 1) (K 3) = 0 := by
  simp [total,products,tensor,column,residue,spread,multiplier,hc]

theorem identity {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ord : mag (X 0 0)+mag (X 0 1) < mag (X 0 2)+mag (X 0 3)) (w : Cutoffs) :
    Tendsto (fun s => dyson4 w p p.BG (Y s) - Local.four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (timeOrder w p (X 0) - divergent p (X 0) w w - finitePair p (X 0) w w
        + complementary w p (X 0))) := by
  have t := all_soft p H g pot hg w
  rw [remaining,ordering,ite_eq_right ord.ne,add_zero,decompose p _ ord,← sub_sub] at t
  exact t
end MWZ.Flux
