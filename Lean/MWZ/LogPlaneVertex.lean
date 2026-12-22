module
public import MWZ.LogPlaneTrees
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Actual rotated-theory insertions, phases and external legs as entire functions of log time. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window
variable (p : Model) (b : Bool) (j : Vec) (dot : Bool) {t : ℝ}

def phaseAt (q : Bool) (A z : ℂ) :=
  MWZ.Window.charge q A * exp (p.l*z*(if q then I else -I))

lemma phase_edge (q : Bool) (A : ℂ) (t : ℝ) :
    phaseAt p q A (edge t) = MWZ.Window.charge q (A * Modes.osc p.l (-t)) := by
  cases q <;> simp only [phaseAt,MWZ.Window.charge,edge,Modes.osc,ix,Bool.false_eq_true,ite_false,ite_true,
    ofReal_mul,map_mul,← Complex.exp_conj,conj_ofReal,conj_I]

def gg (u : Bool) (i j : Vec) (z : ℂ) :=
  -(eta z)^2 * (if u then (scalar i j:ℂ) else 1)
def interaction (z : ℂ) : Source → ℂ
  | .charged q none _ _ => phaseAt p q (-p.α/(2*(p.Λ:ℂ)^2)) z
  | .charged q (some u) i j =>
      phaseAt p q ((1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2) z * gg u i j z
  | .mixing q false => phaseAt p q (-I*p.α/(p.Λ:ℂ)) z
  | .mixing q true =>
      phaseAt p q (-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ)) z * (-eta z)
  | .current => -2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ) * (-eta z)
  | .contact q => phaseAt p q (I*p.α/(6*(p.Λ:ℂ)^3)) z
  | .neutral u i j => (1-(p.c:ℂ))/(p.Λ:ℂ)^2 * gg u i j z

lemma interaction_diff (S : Source) : Differentiable ℂ (fun z => interaction p z S) := by
  cases S with
  | charged q x i j => cases x <;> simp only [interaction,phaseAt,gg,eta] <;> fun_prop
  | mixing q x => cases x <;> simp only [interaction,phaseAt,eta] <;> fun_prop
  | _ => simp only [interaction,phaseAt,gg,eta]; fun_prop

lemma interaction_edge (ht : t < 0) (S : Source) :
    interaction p (edge t) S = MWZ.Window.factor p t S := by
  cases S with
  | charged q x i j => cases x <;> simp only [interaction,phase_edge,gg,edge_eta ht,MWZ.Window.factor,fac]
  | mixing q x => cases x <;> simp only [interaction,phase_edge,edge_eta ht,MWZ.Window.factor]
  | current => simp only [interaction,edge_eta ht,MWZ.Window.factor]
  | contact q => simp only [interaction,phase_edge,MWZ.Window.factor]
  | neutral => simp only [interaction,gg,edge_eta ht,MWZ.Window.factor,fac]

def lamp (z : ℂ) :=
  (if dot then (mag j:ℂ)^2 * eta z else 1+I*mag j*(Dyson.branchSign b*eta z)) *
    (extNorm (mag j)*exp (-I*mag j*Dyson.branchSign b*eta z))

lemma light_diff : Differentiable ℂ (lamp b j dot) := by
  cases dot <;> unfold lamp <;> simp only [ite_true,Bool.false_eq_true,ite_false,eta] <;> fun_prop

lemma light_edge (hj : 0 < mag j) (ht : t < 0) :
    lamp b j dot (edge t) = Window.external j dot b t := by
  cases dot
  · rw [Window.external,ite_eq_right (by decide),Dyson.external_eq (fun _ => mag j) (i := 0) hj]
    simp only [lamp,edge_eta ht,Bool.false_eq_true,ite_false]
    rfl
  · rw [Window.external,ite_eq_left rfl,Dyson.slope_eq (fun _ => mag j) (i := 0) hj b ht]
    simp only [lamp,edge_eta ht,ite_true]
    rfl
end MWZ.LogPlane
