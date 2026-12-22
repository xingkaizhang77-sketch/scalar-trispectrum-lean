module
public import MWZ.SwitchingBalance
public import Mathlib.Analysis.Complex.Liouville
/-! Bound the derivative of the early BD mode by a Cauchy circle lying entirely inside its decay sector. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

lemma cauchy {z : ℂ} {R C : ℝ} {f : ℂ → ℂ} (h : 0<R)
    (d : Differentiable ℂ f) (u : ∀ x ∈ Metric.sphere z R, ‖f x‖ ≤ C) :
    ‖deriv f z‖ ≤ C/R := by
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 h d.diffContOnCl u
variable {k m : ℝ} (hk : 0<k) (hm : m ≠ 0)
include hk hm in
lemma circle (h : Allowed θ φ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : Bool) (x y : ℝ), θ/3 ≤ y → y≤θ →
      ‖deriv (Ray.good a k m) (Ray.onRay a x y)‖ ≤ C * Ray.radiusPower x := by
  obtain ⟨A,n,u⟩ := Ray.out_bound hm
  let R := min (θ/6) ((Real.pi-θ)/2)
  have rp : 0<R := by exact lt_min (by linarith [h.pos]) (by linarith [h.sector])
  refine ⟨A*Real.exp (3/2*R)/R,by positivity,fun a x y hy ys => ?_⟩
  rw [div_mul_eq_mul_div]
  have d : Differentiable ℂ (Ray.good a k m) := by
    cases a
    · exact pos_diff _ _
    · exact neg_diff _ _
  apply cauchy rp d
  intro z hz
  let t := Ray.onRay a x y
  have e : ‖z-t‖=R := by rw [← dist_eq_norm];exact hz
  have i := abs_le.mp ((abs_im_le_norm (z-t)).trans e.le)
  have r := (re_le_norm (z-t)).trans e.le
  rw [sub_re,show t.re=x by cases a <;> simp [t,Ray.onRay,Ray.point]] at r
  have g : A * Ray.radiusPower z.re ≤ A * Real.exp (3/2*R) * Ray.radiusPower x := by
    unfold Ray.radiusPower
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) n
  apply le_trans _ g
  have c (w : ℂ) (l : 0<w.im) (j : w.im<Real.pi) :
      ‖LogPlane.pos k m w‖ ≤ A * Ray.radiusPower w.re := by
    have f := u hk w.re w.im l j
    simpa only [Ray.point,re_add_im] using f
  have j : R ≤ (Real.pi-θ)/2 := min_le_right _ _
  have m1 : R ≤ θ/6 := min_le_left _ _
  have s := h.sector
  have b := h.pos
  cases a
  · simp [t,Ray.onRay,Ray.point] at i
    exact c z (by linarith) (by linarith)
  · simp [t,Ray.onRay,Ray.point] at i
    change ‖LogPlane.neg k m z‖ ≤ _
    rw [Ray.reflect hk hm,norm_conj]
    exact c (conj z) (by rw [conj_im];linarith) (by rw [conj_im];linarith)

include hk hm in
lemma start_mode (h : Allowed θ φ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : Bool) (w : Cutoffs), w.a≤2*w.b →
      ‖deriv (Ray.good a k m) ((curve w θ φ).z a w.a)‖ ≤ height C w.a := by
  obtain ⟨C,c,r⟩ := circle hk hm h
  refine ⟨C,c,fun a w hw => ?_⟩
  have ha : w.a≤w.b := by linarith [w.hb]
  have v := Pure.range w h (left_mem_Icc.mpr ha)
  rw [coordinates]
  apply r a _ _ _ v.2.1
  apply le_of_mul_le_mul_left _ (neg_pos.mpr w.ha)
  linarith [v.2.2.1,mul_le_mul_of_nonneg_left hw h.pos.le,
    mul_neg_of_pos_of_neg h.pos w.hb]
end MWZ.Switching
