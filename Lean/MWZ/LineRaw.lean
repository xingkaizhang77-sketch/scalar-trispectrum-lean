module
public import MWZ.LineStages
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order

def orderedTag (p : Model) (B : ℂ) (i j s : Vec) (q : Bool) (e x : ℝ) : Tag → ℂ
 | .inl z => staged (rawT p B i j s q z) e x
 | .inr (false,d) => staged (rawU p B i j s q d) e x
 | .inr (true,d) => staged (rawU p B j i s q d) e x

def constantTag (p : Model) (i j : Vec) (e x : ℝ) : Tag → ℂ
 | .inl z => pedestal p (Split.direct p i j true z) 0 e x
 | .inr (false,d) => pedestal p (Split.mixed p i j true d) 0 e x
 | .inr (true,d) => pedestal p (Split.mixed p j i true d) 0 e x

def baseline (p : Model) (i j : Vec) (e x : ℝ) :=
  let z := ∑ a, constantTag p i j e x a
  z + conj z

/-- k³ times the sum of the 28 individual choices, including both orientations. -/
def ledger (p : Model) (B : ℂ) (i j s : Vec) (e x : ℝ) :=
  (mag s:ℂ)^3 * ∑ q : Bool, ∑ z, orderedTag p B i j s q e x z

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
  {i j s : Vec} {e x : ℝ} (hp : Physical p P)
  (hi : 0<mag i) (hj : 0<mag j) (hs : 0<mag s) (he : 0<e) (hx : 0<x)
include h hp hi hj hs he hx

theorem layout (z : Tag) :
    orderedTag p (f 0) i j s true e x z =
      softScale p (mag s) * measuredTag p P i j e x (mag s) z +
      ((mag s:ℂ)^3)⁻¹ * constantTag p i j e x z ∧
    orderedTag p (f 0) i j s false e x z = conj (orderedTag p (f 0) i j s true e x z) := by
  rcases z with z|⟨_|_,d⟩
  · have a := stage_eq (e := e) 0 hx (direct_stage hp hs h i j z)
    exact ⟨a.1.trans (separate hp 0 (fun w => direct_reg w p i j true z)
      (direct_growth p hj hi true z) he hx hs),a.2⟩
  · have a := stage_eq (e := e) 0 hx (mixing_stage hp hs h i hj d)
    exact ⟨a.1.trans (separate hp 0 (fun w => mix_reg w p i j hj true d)
      (mixed_growth p hj hi true d) he hx hs),a.2⟩
  · have a := stage_eq (e := e) 0 hx (mixing_stage hp hs h j hi d)
    exact ⟨a.1.trans (separate hp 0 (fun w => mix_reg w p j i hi true d)
      (mixed_growth p hi hj true d) he hx hs),a.2⟩

theorem exact_split :
    ledger p (f 0) i j s e x = baseline p i j e x +
      (↑((mag s)^(3/2:ℝ)):ℂ) * (posArm p P i j e x (mag s) + conj (posArm p P i j e x (mag s))) := by
  have a : (mag s:ℂ)^3 * ∑ z, orderedTag p (f 0) i j s true e x z =
      (↑((mag s)^(3/2:ℝ)):ℂ) * posArm p P i j e x (mag s) + ∑ z, constantTag p i j e x z := by
    simp only [fun z => (layout h hp hi hj hs he hx z).1,Finset.sum_add_distrib,
      ← Finset.mul_sum,posArm,oriented]
    rw [mul_add,← mul_assoc,scale p hs,mul_inv_cancel_left₀ (pow_ne_zero 3 (ofReal_ne_zero.mpr hs.ne'))]
    ring
  rw [ledger,Fintype.sum_bool,mul_add]
  simp_rw [fun z => (layout h hp hi hj hs he hx z).2,← map_sum]
  have u := congrArg (conj : ℂ → ℂ) a
  rw [map_mul,map_pow,conj_ofReal,map_add,map_mul,conj_ofReal] at u
  rw [u,a,baseline]
  ring
end MWZ.External
