module
public import MWZ.RayVary
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Comparison with fixed external magnitudes and parallel reference momenta. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {w : Cutoffs} {θ e d D t : ℝ} (h : Allowed θ θ) (p : Model) (a q : Bool)
    {i j r : Vec} (ht : t≤w.b) (he : 0≤e) (hd : 0≤d) (hD : |e-d|≤D)
include h ht he hd hD

lemma pairNear (hi : mag i=mag r) (hj : mag j=mag r) (x : Option Bool) :
    Near (node (ray w θ) a (LogPlane.pair p a e q i j x) t)
      (node (ray w θ) a (LogPlane.pair p a d q i j x) t) (2*D)
      (cap w θ a (LogPlane.pair p a 0 q r r x) t) := by
  apply damped h a ht he hd hD (F:=fun z => LogPlane.pair p a z q i j x)
  · intro z v
    simp only [LogPlane.pair,volumeTerm,ofReal_zero,zero_mul,exp_zero]; ring
  · intro z
    cases x with
    | none => simp only [LogPlane.pair,volumeTerm,interaction,LogPlane.lamp,hi,hj,le_refl]
    | some u =>
      have j' : ‖gg u i j z‖ ≤ ‖gg u r r z‖ := by
        cases u
        · simp [gg]
        · simp only [gg,ite_true,norm_mul];exact mul_le_mul_of_nonneg_left (mag_cross hi hj) (norm_nonneg _)
      simp only [LogPlane.pair,volumeTerm,interaction,LogPlane.lamp,hi,hj,norm_mul]
      gcongr

lemma midNear (hi : mag i=mag r) :
    Near (node (ray w θ) a (LogPlane.center p a e i) t)
      (node (ray w θ) a (LogPlane.center p a d i) t) (2*D)
      (cap w θ a (LogPlane.center p a 0 r) t) := by
  apply damped h a ht he hd hD (F:=fun z => LogPlane.center p a z i)
  · intro z v
    simp only [LogPlane.center,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  · intro z
    simp only [LogPlane.center,LogPlane.lamp,hi,le_refl]

lemma endNear (hi : mag i=mag r) (x : Bool) :
    Near (node (ray w θ) a (LogPlane.mix p a e q i x) t)
      (node (ray w θ) a (LogPlane.mix p a d q i x) t) (2*D)
      (cap w θ a (LogPlane.mix p a 0 q r x) t) := by
  apply damped h a ht he hd hD (F:=fun z => LogPlane.mix p a z q i x)
  · intro z v
    simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  · intro z
    simp only [LogPlane.mix,LogPlane.lamp,hi,le_refl]
end MWZ.Pure
