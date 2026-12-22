module
public import MWZ.RotLimit
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



def atB {z : ℂ} (h : Arm z) (σ : Bool) (t : ℝ) := h.run σ t t
lemma atB_eq {z : ℂ} (h : Arm z) (σ : Bool) (t : ℝ) : atB h σ t = h.eval.f t := by
  cases σ
  · exact (h.meet t).symm
  · rfl

/-- Charged latest vertex on a single SK branch. No differenced external
waves and no subtraction of a local solution. The empty subset is the
quartic inflaton interaction on the driven background. -/
def endSum (S : Setup) (l : ℝ) (d : ℂ) (p q r s : Vec) (σ : Bool) (t : ℝ) :=
  (-d)^4 * atB (bare S l) σ t * (ext p σ).f t * (ext q σ).f t * (ext r σ).f t * (ext s σ).f t +
  (-d)^3 * atB (arm1 S l d p) σ t * (ext q σ).f t * (ext r σ).f t * (ext s σ).f t +
  (-d)^3 * atB (arm1 S l d q) σ t * (ext p σ).f t * (ext r σ).f t * (ext s σ).f t +
  (-d)^3 * atB (arm1 S l d r) σ t * (ext p σ).f t * (ext q σ).f t * (ext s σ).f t +
  (-d)^3 * atB (arm1 S l d s) σ t * (ext p σ).f t * (ext q σ).f t * (ext r σ).f t +
  (-d)^2 * atB (arm2 S l d p q) σ t * (ext r σ).f t * (ext s σ).f t +
  (-d)^2 * atB (arm2 S l d p r) σ t * (ext q σ).f t * (ext s σ).f t +
  (-d)^2 * atB (arm2 S l d q r) σ t * (ext p σ).f t * (ext s σ).f t +
  (-d)^2 * atB (arm2 S l d p s) σ t * (ext q σ).f t * (ext r σ).f t +
  (-d)^2 * atB (arm2 S l d q s) σ t * (ext p σ).f t * (ext r σ).f t +
  (-d)^2 * atB (arm2 S l d r s) σ t * (ext p σ).f t * (ext q σ).f t +
  (-d)^1 * atB (arm3 S l d p q r) σ t * (ext s σ).f t +
  (-d)^1 * atB (arm3 S l d p q s) σ t * (ext r σ).f t +
  (-d)^1 * atB (arm3 S l d p r s) σ t * (ext q σ).f t +
  (-d)^1 * atB (arm3 S l d q r s) σ t * (ext p σ).f t

set_option maxHeartbeats 1800000 in
theorem end_difference (S : Setup) (l : ℝ) (d : ℂ) (p q r s : Vec) (t : ℝ) :
    endSum S l d p q r s true t - endSum S l d p q r s false t =
      gap (mag p) t * (charged S l d q r s false false false).f t +
      gap (mag q) t * (charged S l d p r s true false false).f t +
      gap (mag r) t * (charged S l d p q s true true false).f t +
      gap (mag s) t * (charged S l d p q r true true true).f t := by
  simp only [endSum,atB_eq,charged,E.withZero,E.add,E.mul,E.scale,ext,gap]
  ring

/-- Both heavy fields agree between the branches at the turning point.
For a neutral latest vertex we use that common value (Arm.meet). -/
def onBranch (S : Setup) (p q r s : Vec) (σ : Bool) (t : ℝ) :=
  endSum S S.l (-I) p q r s σ t + endSum S (-S.l) I p q r s σ t +
  current S * ((speed (mag p) σ).f t * (mid S S.l (-I) q r s).f t +
    (speed (mag q) σ).f t * (mid S S.l (-I) p r s).f t +
    (speed (mag r) σ).f t * (mid S S.l (-I) p q s).f t +
    (speed (mag s) σ).f t * (mid S S.l (-I) p q r).f t) +
  pair S * ((gradient p q σ).f t * (mid2 S S.l (-I) r s).f t +
    (gradient p r σ).f t * (mid2 S S.l (-I) q s).f t +
    (gradient q r σ).f t * (mid2 S S.l (-I) p s).f t +
    (gradient p s σ).f t * (mid2 S S.l (-I) q r).f t +
    (gradient q s σ).f t * (mid2 S S.l (-I) p r).f t +
    (gradient r s σ).f t * (mid2 S S.l (-I) p q).f t)

def closedNumerator (S : Setup) (p q r s : Vec) : Wave := fun t =>
  onBranch S p q r s true t - onBranch S p q r s false t

set_option maxHeartbeats 1800000 in
theorem branch_difference (S : Setup) (p q r s : Vec) :
    closedNumerator S p q r s = (allTrees S p q r s).f := by
  funext t
  have h := end_difference S S.l (-I) p q r s t
  have j := end_difference S (-S.l) I p q r s t
  unfold closedNumerator onBranch
  rw [show endSum S S.l (-I) p q r s true t = _ from (sub_eq_iff_eq_add.mp h),
      show endSum S (-S.l) I p q r s true t = _ from (sub_eq_iff_eq_add.mp j)]
  simp only [allTrees,N4.add,lastOne,lastTwo,N4.scale,joinLast,vgap,ggap]
  ring

def fourSK (S : Setup) (α Λ : ℝ) (p q r s : Vec) (b : ℝ) : ℂ :=
  norm4 α Λ p q r s * ∫ t in S.a..b, closedNumerator S p q r s t / (t:ℂ)^4

theorem sum_before_limit (S : Setup) (p q r s : Vec) :
    (closedNumerator S p q r s =O[future] fun t => t^4) ∧
    bounded (fun t => closedNumerator S p q r s t / (t:ℂ)^4) ∧
    IntervalIntegrable (fun t => closedNumerator S p q r s t / (t:ℂ)^4) volume S.a 0 := by
  rw [branch_difference]
  exact ⟨numerator_order _ _ _ _ _,no_pole _,ordinary_integrable _ S.ha⟩

theorem common_future (S : Setup) (α Λ : ℝ) (p q r s : Vec) :
    Tendsto (fourSK S α Λ p q r s) future (𝓝 (fourSK S α Λ p q r s 0)) := by
  unfold fourSK
  rw [branch_difference]
  exact rotated4_limit S α Λ p q r s

end MWZ.Late
