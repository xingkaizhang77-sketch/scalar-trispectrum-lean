module
public import MWZ.JetBare
/-! Pair the earlier current with the later signed sum. This result
keeps both signs of each heavy mode and both orientations. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Branch (Point joint)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def off (K : Mom) (t : Point) :=
  ∑ q : Bool, ∑ u : Bool, ∑ b : Bool,
    (amp 1 p.m b u * bare p (K 0) (K 1) q t.1 (!b) (index p.m u)) *
      (amp 1 p.m (!b) (!u) * Branch.signed p (K 2) (K 3) (!q) (!u) t.2)

lemma subtract (m : ℝ) (X Y Z : Block) :
    Local.products m (X-Y) Z false =
      Local.products m X Z false - Local.products m Y Z false := by
  simp only [Local.products,tensor,column,Bool.false_eq_true,ite_false,Pi.sub_apply,mul_sub,
    sub_mul,Finset.sum_sub_distrib]

theorem integral (K : Mom) (h1 : 0 < mag (K 1)) (h3 : 0 < mag (K 3))
    (e : mag (K 0) = mag (K 1)) (f : mag (K 2) = mag (K 3))
    (z : K 0 + K 1 = 0) (y : K 2 + K 3 = 0) (hl : 0<p.l) :
    Tendsto (off p K) joint
      (𝓝 (Local.selected p (K 1) (K 3) false - Trace.harmonics p K)) := by
  have h : Trace.harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p h1 h3]
    simp only [Trace.harmonics,Trace.mode,Flux.exact_phase p h1 h3]
  rw [h,Local.selected,Flux.total,← Finset.sum_sub_distrib]
  simp only [← subtract]
  simp only [Local.products,tensor,column,Bool.false_eq_true,ite_false,← mul_add]
  have l : Tendsto Prod.fst joint atTop := tendsto_fst
  have r : Tendsto Prod.snd joint atTop := tendsto_snd
  exact tendsto_finsetSum Finset.univ fun q _ =>
    tendsto_finsetSum Finset.univ fun u _ =>
    tendsto_finsetSum Finset.univ fun b _ =>
      ((((limit p h1 q (!b) e z hl u).comp l).const_mul _).mul
        (((Branch.signed_limit p h3 f y (!q) (!u)).comp r).const_mul _))

lemma orient (i j : Vec) :
    Local.selected p i j true = Local.selected p j i false := by
  simp only [Local.selected,Local.products,← swap _ _ true,Bool.not_true,Fintype.sum_bool,
    Bool.not_false]
  abel

include H in
lemma sorted (ha : p.α≠0) :
    let K := X 0
    let B := sortedMom K
    Local.selected p (B 1) (B 3) false = Local.printedLocal p (mag (K 1)) (mag (K 3)) := by
  intro K B
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have u : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,K,H.pairs.1,H.pairs.2,show mag (X 0 3)+mag (X 0 3) < mag (X 0 1)+mag (X 0 1) ↔
      mag (X 0 3) < mag (X 0 1) by constructor <;> intro <;> linarith]
  rw [← Local.identify p _ _ b c ha,← u]
  dsimp only [B,sortedMom]
  cases flipAt K
  · rfl
  · exact (orient p (K 1) (K 3)).symm
end MWZ.Surface
