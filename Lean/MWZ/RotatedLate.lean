module
public import MWZ.RotContact
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



/-- Generic external vectors. The zero internal momentum at the strictly
collapsed point is excluded. Small nonzero internal momenta are allowed. -/
structure Legs where
  p : Vec
  q : Vec
  r : Vec
  s : Vec
  conservation : p+q+r+s = 0
  nonzero : ∀ k ∈ [p,q,r,s,p+q,p+r,p+s,q+r,q+s,r+s,p+q+r,p+q+s,p+r+s,q+r+s], 0 < mag k

def Legs.used (x : Legs) : List Vec :=
  [x.p,x.q,x.r,x.s,x.p+x.q,x.p+x.r,x.p+x.s,x.q+x.r,x.q+x.s,x.r+x.s,
   x.p+x.q+x.r,x.p+x.q+x.s,x.p+x.r+x.s,x.q+x.r+x.s]

open Classical in
/-- A total function is required by Setup. The value off the 14 possible
nonempty proper subsets is immaterial. -/
def Legs.route (x : Legs) (k : Vec) := if k ∈ x.used then mag k else 1
lemma Legs.exact (x : Legs) (k : Vec) (h : k ∈ x.used) : x.route k = mag k := by
  simp [Legs.route,h]
lemma Legs.pos (x : Legs) (k : Vec) : 0 < x.route k := by
  unfold Legs.route
  split
  · next h => exact x.nonzero k h
  · exact zero_lt_one

def physical (M : Model) (x : Legs) {a : ℝ} (ha : a < 0) : Setup :=
  bdSetup a M.m M.c M.l ha (Action.mu_pos M.principal).ne' x.route x.pos

def treeBD (M : Model) (x : Legs) {a : ℝ} (ha : a < 0) : Wave :=
  fourSK (physical M x ha) M.α M.Λ x.p x.q x.r x.s

/-- Main theorem for the rotated tree expression at finite initial time,
using the actual Bunch–Davies modes of the model. -/
theorem late_time (M : Model) (x : Legs) {a : ℝ} (ha : a < 0) :
    Tendsto (treeBD M x ha) future (𝓝 (treeBD M x ha 0)) :=
  common_future _ _ _ _ _ _ _

/-- With both powers of the source strength restored, the no-heavy-leg
term has precisely the fourth derivative of the rotated source evaluated
on the background. -/
theorem background_factor (M : Model) (x : Legs) {a : ℝ} (ha : a < 0) :
    (M.α:ℂ)^2 * contactCoeff (physical M x ha) =
    (M.α:ℂ) * (χ M.α (-M.l) M.m + χ M.α M.l M.m) := by
  unfold contactCoeff
  rw [chi_eq,chi_eq]
  change (M.α:ℂ)^2 * (χ 1 (-M.l) M.m + χ 1 (- -M.l) M.m) = _
  rw [neg_neg]
  simp only [χ,ofReal_one]
  ring

end MWZ.Late
