module
public import MWZ.RayNode
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Bookkeeping at each vertex after attaching its incident lines. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

def weight {u : Cutoffs} (g : Path u) (a : Bool) (F : SourceFn) (H : ℝ → ℝ) (t : ℝ) :=
  ‖node g a F t‖ * H t
def Held (b θ φ : ℝ) (a : Bool) (F : SourceFn) (H : ℝ → ℝ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ w : Cutoffs, w.b=b → ∀ t∈Icc w.a w.b, weight (curve w θ φ) a F H t ≤ C

variable {b θ φ s r e A : ℝ} (h : Allowed θ φ) (hA : 0≤A) (p : Model) (a q : Bool) {i j : Vec}

lemma held {g d : ℝ} {F : SourceFn} {H : ℝ → ℝ}
    (hf : Grade b (vertex θ φ a F) g)
    (hl : Grade b (fun _ t => (H t:ℂ)) d) (hd : g+d<0) :
    Held b θ φ a F H := by
  obtain ⟨C,nC,u⟩ := (hf.mul hl).close hd
  refine ⟨C,nC,fun w hw t ht => ?_⟩
  have z := u w hw t ht
  rw [norm_mul,norm_real,Real.norm_eq_abs] at z
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans z

include h hA
lemma left (he : 0≤e) (hi : 0<mag i) (hj : 0<mag j) (x : Option Bool)
    (hs : 3*s < 4*(mag i+mag j)) :
    Held b θ φ a (LogPlane.pair p a e q i j x) (budget b θ A s) := by
  apply held a (pairG h a p q he hi hj x) (chargeGrade θ s hA)
  unfold energy
  linarith [mul_lt_mul_of_pos_right hs h.pos]

lemma mid (he : 0≤e) (hi : 0<mag i) (hs : 3*(s+r)<4*mag i) :
    Held b θ φ a (LogPlane.center p a e i) (fun z => budget b θ A s z * budget b θ A r z) := by
  have j := (chargeGrade (b:=b) θ s hA).mul (chargeGrade θ r hA)
  simp only [← ofReal_mul] at j
  apply held a (centerG h a p he hi) j
  unfold energy
  linarith [mul_lt_mul_of_pos_right hs h.pos]

lemma last (he : 0≤e) (hi : 0<mag i) (y : Bool) :
    Held b θ φ a (LogPlane.mix p a e q i y) (budget b θ A (mag i)) := by
  apply held a (mixG h a p q he hi y) (chargeGrade θ (mag i) hA)
  unfold energy
  linarith [mul_pos hi h.pos]
end MWZ.Pure
