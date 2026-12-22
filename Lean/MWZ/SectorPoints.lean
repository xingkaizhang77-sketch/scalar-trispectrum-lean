module
public import MWZ.SectorCost
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Joint past limit with a fixed final surface. Convergence of contour points, their Jacobians and ordered kernels. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable (w : Cutoffs) (θ : ℝ) (d a b : Bool)
def clip (x : ℝ) : Cutoffs :=
  ⟨min x w.b,w.b,lt_of_le_of_lt (min_le_right _ _) w.hb,w.hb⟩

lemma past : Tendsto (fun x => (clip w x).a) atBot atBot :=
  tendsto_atBot.2 fun u => (eventually_le_atBot u).mono fun _ h => (min_le_left _ _).trans h

lemma pts (t : ℝ) : Tendsto (fun x => (path (clip w x) θ d).z a t) atBot
    (𝓝 ((ray w θ).z a t)) := by
  cases d
  · exact tendsto_const_nhds
  have h : Tendsto (fun x => t/(clip w x).a) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp (past w)).const_mul t
  have u : Tendsto (fun x => taper (clip w x) t) atBot (𝓝 (1-w.b/t)) := by
    simpa [taper,clip] using ((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const (1-w.b/t)
  exact (u.ofReal.const_mul _).const_add _

lemma slope (t : ℝ) : Tendsto (fun x => (path (clip w x) θ d).d a t) atBot
    (𝓝 ((ray w θ).d a t)) := by
  cases d
  · exact tendsto_const_nhds
  have h (s : ℝ) : Tendsto (fun x => s/(clip w x).a) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp (past w)).const_mul s
  have u : Tendsto (fun x => speed (clip w x) t) atBot (𝓝 (w.b/t^2)) := by
    simpa [speed,clip] using ((h (-1)).mul_const (1-w.b/t)).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub (h t)).mul_const (w.b/t^2))
  exact (u.ofReal.const_mul _).const_add _

lemma single (F : SourceFn) (t : ℝ) :
    Tendsto (fun x => node (path (clip w x) θ d) a F t) atBot (𝓝 (node (ray w θ) a F t)) :=
  ((slope w θ d a t).const_mul ((t:ℂ)^4)).mul
    (F.diff.continuous.continuousAt.tendsto.comp (pts w θ d a t))

lemma line (s m t u : ℝ) :
    Tendsto (fun x => LogPlane.bond (path (clip w x) θ d) a b s m t u) atBot
      (𝓝 (LogPlane.bond (ray w θ) a b s m t u)) := by
  have p := (pos_diff s m).continuous
  have n := (neg_diff s m).continuous
  have h := pts w θ d a t
  have j := pts w θ d b u
  have f := (p.continuousAt.tendsto.comp h).mul (n.continuousAt.tendsto.comp j)
  have g := (n.continuousAt.tendsto.comp h).mul (p.continuousAt.tendsto.comp j)
  unfold LogPlane.bond LogPlane.kernel
  cases a <;> cases b <;> cases decide (u<t) <;> first | exact f | exact g

lemma double (s m : ℝ) (F G : SourceFn) (t u : ℝ) :
    Tendsto (fun x => twoBody (path (clip w x) θ d) a b s m F G t u) atBot
      (𝓝 (twoBody (ray w θ) a b s m F G t u)) :=
  (single w θ d a F t).mul ((single w θ d b G u).mul (line w θ d a b s m t u))
end MWZ.Sector
