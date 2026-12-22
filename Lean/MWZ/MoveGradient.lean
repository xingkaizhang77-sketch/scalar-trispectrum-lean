module
public import MWZ.MoveVertex
import all Clock.ContactSurface
open Complex MeasureTheory Filter Set Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving

private theorem trace (l v : ℝ) {k : ℝ} (hk : 0 < k) {f : Wave} {σ N : ℂ} (hσ : σ^2=1)
    (h : PlanePoly k σ f) (u : quad (fun t => f t - N)) :
    Reads (fun c => (c.window l v).surf f - N * (↑(-c.b:ℝ):ℂ)^s (l+v)) 0 := by
  have b : bounded (power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp ht))]
    simp [ix]
  have d := ((b.times u).decay v).neg
  rw [neg_zero] at d
  have m : Tendsto (fun t => endpoint l v f t - N * (↑(-t:ℝ):ℂ)^s (l+v)) future (𝓝 0) := by
    apply d.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 0 at ht
    have ne := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
    have e := Ray.power_eq l v ht
    rw [cpow_sub _ _ ne,cpow_one] at e
    rw [endpoint, (eq_div_iff ne).mp e |>.symm, ofReal_neg]
    have tn := ofReal_ne_zero.mpr ht.ne
    field_simp
    ring
  convert sub_zero_read (future_read _ m) (past_zero l v hk hσ h) using 1
  ext c : 1
  simp only [Bulk.Window.surf,Bulk.Window.edge,Cutoffs.window,endpoint]
  ring

lemma fac (l v : ℝ) :
    factor (l+v) = -(Δ v+ix l)*s (l+v)/2 := by
  unfold factor Δ s ix
  push_cast
  linear_combination ((↑l + ↑v : ℂ)^2/2)*I_sq

lemma cur (l v : ℝ) (x : ℂ) : current (Δ v) (ix l) x = factor (l+v)*x := by
  rw [fac]
  unfold current move Δ s ix
  push_cast
  ring

open MWZ.Window MWZ.Window.Split
variable (p : Model) (k : ℝ) (q a : Bool) (v : ℝ)
def grad (c : Cutoffs) :=
  let U := Dyson.leg k a
  (c.window (freq p q) v).avg (cross U U (-U.k^2))

theorem read_grad (hk : 0 < k) :
    Reads (grad p k q a v)
      (factor (freq p q+v)*(size k (freq p q+v)*value (freq p q+v) (1/4) 0 (phase a))) := by
  let U := Dyson.leg k a
  let l := freq p q
  have h := light_data k (Dyson.branchSign a) (Dyson.branch_sq a)
  have g := h.prod h
  have t := trace l v (add_pos hk hk) (Dyson.branch_sq a) g.field g.jet.value
  have b : quad (fun t => vel (dp U U) t - 0) := by
    apply g.jet.slope.neg_left.congr_left
    intro x
    simp only [vel,Bulk.logDeriv,dp,U,Dyson.leg,sub_zero]
    ring
  have u := trace l v (add_pos hk hk) (Dyson.branch_sq a) g.slope.vel b
  have f := (((read_contact p k q a v hk).scale (factor (l+v))).add
    (u.scale (-1/2))).add (t.scale (-(Δ v+ix l)/2))
  simp only [mul_zero,add_zero] at f
  apply reads_window f
  intro c _
  have j := closed_avg (c.window l v) (pair U U rfl)
  rw [cur] at j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,grad,Split.contact,ct,zero_mul,sub_zero]
  have r : factor (l+v) * ((↑(-c.b:ℝ):ℂ)^s (l+v)/s (l+v)) =
      -(Δ v+ix l)/2 * (↑(-c.b:ℝ):ℂ)^s (l+v) := by
    rw [fac]
    have sn := s_ne (l+v)
    field_simp
  dsimp only [l,U,dp,Dyson.leg] at j r ⊢
  linear_combination j - extNorm k^2*r
end MWZ.Moving
