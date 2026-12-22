module
public import MWZ.RaySwitch
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform costs with an extra time factor to differentiate a switch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable (w : Cutoffs) {θ A σ : ℝ} (h : Allowed θ θ) (hA : 0≤A)
  (p : Model) (a q : Bool) {i : Vec}
def cap (θ : ℝ) (a : Bool) (F : SourceFn) (t : ℝ) :=
  (1+|t|)*‖node (ray w θ) a F t‖
def Tight (θ : ℝ) (a : Bool) (F : SourceFn) (H : ℝ → ℝ) :=
  ∃ C, 0≤C ∧ ∀ t≤w.b, cap w θ a F t * H t ≤ C

lemma tight {g d : ℝ} {F : SourceFn} {H : ℝ → ℝ}
    (hf : Grade w.b (vertex θ θ a F) g)
    (hl : Grade w.b (fun _ t => (H t:ℂ)) d) (hd : g+d<0) :
    Tight w θ a F H := by
  have f : Grade w.b (fun _ t => (↑(1+|t|):ℂ)) 0 := by
    apply ((Grade.fixed w.b (1:ℂ)).add (f:=_) (g:=fun _ t => (↑|t|:ℂ)) ?_).dominated
    · intro u _ t _
      simp
    apply clockSize.dominated
    intro u _ t _
    simp
  obtain ⟨C,nC,v⟩ := ((f.prefix hf).mul hl).close hd
  refine ⟨C,nC,fun t ht => ?_⟩
  let u : Cutoffs := ⟨t,w.b,ht.trans_lt w.hb,w.hb⟩
  have z := v u rfl t ⟨le_rfl,ht⟩
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1+|t|),vertex,diag] at z
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (show 0≤cap w θ a F t by unfold cap;positivity)).trans z

include h hA
lemma cap_pair (hi : 0<mag i) (x : Option Bool) (hs : 3*σ<mag i) :
    Tight w θ a (LogPlane.pair p a 0 q i i x) (budget w.b θ A σ) := by
  apply tight w a (pairG h a p q le_rfl hi hi x) (chargeGrade θ σ hA)
  unfold energy
  linarith [mul_lt_mul_of_pos_right hs h.pos,mul_pos hi h.pos]
lemma cap_mid (hi : 0<mag i) (hs : 3*σ<mag i) :
    Tight w θ a (LogPlane.center p a 0 i) (fun z => budget w.b θ A σ z * budget w.b θ A (mag i) z) := by
  have j := (chargeGrade (b:=w.b) θ σ hA).mul (chargeGrade θ (mag i) hA)
  simp only [← ofReal_mul] at j
  apply tight w a (centerG h a p le_rfl hi) j
  unfold energy
  linarith [mul_lt_mul_of_pos_right hs h.pos]
lemma cap_last (hi : 0<mag i) (y : Bool) :
    Tight w θ a (LogPlane.mix p a 0 q i y) (budget w.b θ A (mag i)) := by
  apply tight w a (mixG h a p q le_rfl hi y) (chargeGrade θ (mag i) hA)
  unfold energy
  linarith [mul_pos hi h.pos]
end MWZ.Pure
