module
public import MWZ.RayCost
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Convergence of ordered integrands as the initial surface recedes. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable (w : Cutoffs) (θ φ : ℝ) (a b : Bool)

lemma vanish (s : ℝ) : Tendsto (fun x => s/(clip w x).a) atBot (𝓝 0) := by
  simpa [div_eq_mul_inv] using ((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp (past w)).const_mul s

lemma pts (t : ℝ) : Tendsto (fun x => (curve (clip w x) θ φ).z a t) atBot
    (𝓝 ((ray w θ).z a t)) := by
  have u : Tendsto (fun x => tilt (clip w x) θ φ t) atBot (𝓝 (θ*(1-w.b/t))) := by
    simpa [tilt,clip] using ((vanish w (t-w.b)).const_mul (φ-θ)).const_add (θ*(1-w.b/t))
  simpa only [curve,ray,dir,ofReal_mul,mul_assoc] using
    (u.ofReal.const_mul (if a then -I else I)).const_add (LogPlane.edge t)

lemma slope (t : ℝ) : Tendsto (fun x => (curve (clip w x) θ φ).d a t) atBot
    (𝓝 ((ray w θ).d a t)) := by
  have u : Tendsto (fun x => derivY (clip w x) θ φ t) atBot (𝓝 (θ*(w.b/t^2))) := by
    simpa [derivY,clip] using (vanish w (φ-θ)).const_add (θ*(w.b/t^2))
  simpa only [curve,ray,dir,ofReal_mul,mul_assoc] using
    (u.ofReal.const_mul (if a then -I else I)).const_add ((t:ℂ)⁻¹)

lemma single (F : SourceFn) (t : ℝ) :
    Tendsto (fun x => node (curve (clip w x) θ φ) a F t) atBot (𝓝 (node (ray w θ) a F t)) :=
  ((slope w θ φ a t).const_mul ((t:ℂ)^4)).mul
    (F.diff.continuous.continuousAt.tendsto.comp (pts w θ φ a t))

lemma line (s m t u : ℝ) :
    Tendsto (fun x => LogPlane.bond (curve (clip w x) θ φ) a b s m t u) atBot
      (𝓝 (LogPlane.bond (ray w θ) a b s m t u)) := by
  have p := (pos_diff s m).continuous
  have n := (neg_diff s m).continuous
  have h := pts w θ φ a t
  have j := pts w θ φ b u
  have f := (p.continuousAt.tendsto.comp h).mul (n.continuousAt.tendsto.comp j)
  have g := (n.continuousAt.tendsto.comp h).mul (p.continuousAt.tendsto.comp j)
  unfold LogPlane.bond LogPlane.kernel
  cases a <;> cases b <;> cases decide (u<t) <;> first | exact f | exact g

lemma double (s m : ℝ) (F G : SourceFn) (t u : ℝ) :
    Tendsto (fun x => twoBody (curve (clip w x) θ φ) a b s m F G t u) atBot
      (𝓝 (twoBody (ray w θ) a b s m F G t u)) :=
  (single w θ φ a F t).mul ((single w θ φ b G u).mul (line w θ φ a b s m t u))
end MWZ.Pure
