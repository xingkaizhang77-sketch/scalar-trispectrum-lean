module
public import MWZ.JoinRight
/-! Unequal Wightman weights on the earlier side. In particular they
are not replaced by a uniform sum over signs. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

def packet (X : Block) :=
  ∑ b : Bool, (amp 1 p.m b u * amp 1 p.m (!b) (!u)) * X (!b) (index p.m u)

lemma products (X Y : Block) :
    Local.products p.m X Y false =
      ∑ u : Bool, packet p u X * sumAt (index p.m (!u)) Y := by
  unfold Local.products
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [tensor,column,packet,Bool.false_eq_true,ite_false,sumAt,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  ring

lemma contact (j : Vec) :
    packet p u (Common.ctOnly p j q w) =
      deltaWeight p.m 1 u u * Common.ctOnly p j q w true (index p.m u) := by
  have z := Common.balanced p j q w (index p.m u)
  rw [sumAt,add_comm] at z
  have g := eq_neg_of_add_eq_zero_left z
  simp only [packet,Fintype.sum_bool,amp,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
    Fintype.sum_unique,Bool.not_true,Bool.not_false,Bool.not_not,ite_true,Bool.false_eq_true,
    ite_false,g]
  ring

lemma combine (i j : Vec) :
    packet p u (Common.actual p i j q w) = packet p u (rawAt w p i j q) +
      deltaWeight p.m 1 u u * Common.ctOnly p j q w true (index p.m u) := by
  rw [← contact]
  simp only [Common.actual,packet,Pi.add_apply,mul_add,Finset.sum_add_distrib]

variable {i j : Vec} (hj : 0<mag j)

def earlier (i j : Vec) (a : ℝ) :=
  Join.past (fun W => packet p u (Common.actual p i j q W)) a

include hj in
lemma weighted (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) :
    First (fun W => packet p u (Common.actual p i j q W))
      (packet p u (Common.arm p j q)) := by
  simp only [packet,Fintype.sum_bool]
  exact ((actual p hj q (!true) eq hz hl u).scale _).add
    ((actual p hj q (!false) eq hz hl u).scale _)

include hj in
lemma earlier_limit (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) :
    Tendsto (fun h : ℝ => if hh : 0<h then packet p u (Common.actual p i j q (phys w hh))
        else 0) pos0 (𝓝 (earlier p q u i j w.a)) := by
  apply (((weighted p q u hj eq hz hl).converges w.a w.ha).comp (Mean.towards w.hb)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have r := mem_Ioi.mp hh
  simp only [Function.comp_apply,closing,dite_eq_left r,
    dite_eq_left (show w.a<0 ∧ h*w.b<0 from ⟨w.ha,mul_neg_of_pos_of_neg r w.hb⟩)]
  rfl
end MWZ.Join
