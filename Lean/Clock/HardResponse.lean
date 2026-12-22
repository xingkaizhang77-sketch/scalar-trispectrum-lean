module
public import Clock.Truncation

/-! One explicit hard-response approximation connects Appendix B to the
general triangle. H is normalized to the quartic vertex. No soft or
hard coefficient needs to be divided out for the finite error identity. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.InIn

def symbol (l m r : ℝ) := m^2+(r*(l-m))^2-(l-r*(l-m))^2
def response (l m : ℝ) := tri (fun x => -((l-m)*(1-x))/symbol l m x)

lemma responses (l m r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1) :
    response l m r t u = B l m r t u ∧
    3-(l-m)*A l m r t u = 2*m*B l m r t u := by
  have eq (x : ℝ) (hx : 2*x ≤ 1) :
      -((l-m)*(1-x))/symbol l m x = (1-x)/den l m x ∧
      1-(l-m)*((1-2*x)/den l m x)=2*m*((1-x)/den l m x) := by
    have hp : 0 < den l m x := by unfold den;nlinarith
    have hn := sub_pos.mpr hl
    rw [show symbol l m x = -(l-m)*den l m x by unfold symbol den;ring]
    constructor
    · field_simp
    · field_simp;unfold den;ring
  unfold response B A tri
  dsimp only
  rw [(eq r hr).1,(eq t ht).1,(eq u hu).1]
  refine ⟨rfl,?_⟩
  linear_combination (eq r hr).2 + (eq t ht).2 + (eq u hu).2

lemma sensitivity (d t z g Q H h : ℂ) :
    softResult d t z g Q H - softResult d t z g Q h =
      (1-d)^2*g*(-d*z+d^2*t^2/z)*(H-h) := by
  unfold softResult
  ring

def principal (d l m b : ℝ) :=
  (1-d)^2*(1+d*(4-3*l/m-2*m*b)+d^2*(-4*l^2/(m*(m+l))+2*l^2/m*b))

lemma principal_eq (d l m r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1) :
    principal d l m (response l m r t u) = softWeights d l m r t u := by
  obtain ⟨h,e⟩ := responses l m r t u hl hm hr ht hu
  have h₁ : 0 < l+m := by linarith
  have h₂ : 0 < m+l := by linarith
  rw [h]
  unfold principal softWeights
  have eb : B l m r t u = (3-(l-m)*A l m r t u)/(2*m) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  simp only [eb,add_comm m l]
  field_simp
  ring

lemma scale_soft (d l m : ℝ) (n : ℝ) (hn : 0 < n) (H : ℂ) :
    softResult d (ix (n*l)) (Δ (-(n*m))) 1 1 H =
    softResult d (ix l) (3/2*(n⁻¹:ℝ)-ix m) 1 1 (n*H) := by
  have hn' := ofReal_ne_zero.mpr hn.ne'
  have e : Δ (-(n*m)) = (n:ℂ)*(3/2*(n⁻¹:ℝ)-ix m) := by
    simp only [Δ,ix,ofReal_neg,ofReal_mul,ofReal_inv]
    field_simp
    ring
  rw [e,show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  generalize (3/2:ℂ)*(n⁻¹:ℝ)-ix m = z
  unfold softResult
  rw [← mul_sub]
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  field_simp

lemma soft_asymptotic (d l m r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hs : r+t+u = 1) (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1)
    (H : Wave) (hH : Tendsto (fun n : ℝ => n*H n) atTop (𝓝 (2*ix (response l m r t u)))) :
    Tendsto (fun n : ℝ => softResult d (ix (n*l)) (Δ (-(n*m))) 1 1 (H n))
      atTop (𝓝 (↑(total d l m (shape l m r t u)):ℂ)) := by
  let b := response l m r t u
  have hn : -ix m ≠ 0 := by
    intro h
    have := congrArg im h
    simp [ix,hm.ne'] at this
  have ht' : -ix m - ix l ≠ 0 := by
    intro h
    have := congrArg im h
    simp [ix] at this
    linarith
  have hc : ContinuousAt (fun p : ℂ × ℂ => softResult d (ix l) p.1 1 1 p.2)
      (-ix m,2*ix b) := by
    unfold softResult
    fun_prop (disch := first | exact hn | exact mul_ne_zero hn ht')
  have hz : Tendsto (fun n : ℝ => (3/2:ℂ)*(n⁻¹:ℝ)-ix m) atTop (𝓝 (-ix m)) := by
    simpa using ((continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul (3/2:ℂ)).sub_const (ix m)
  have e : softResult d (ix l) (-ix m) 1 1 (2*ix b) = ↑(principal d l m b) := by
    unfold softResult principal ix
    push_cast
    simp only [div_eq_mul_inv,mul_inv,inv_I,inv_neg]
    rw [show  -((m:ℂ)*I)-l*I = -((m:ℂ)+l)*I by ring]
    simp only [mul_inv,inv_I,inv_neg]
    ring_nf
    rw [show I^4=1 by rw [show 4=2*2 by decide,pow_mul,I_sq];norm_num,I_sq]
    ring
  rw [← triangle d r t u hl hm hs hr ht hu,← principal_eq d l m r t u hl hm hr ht hu,← e]
  apply (hc.tendsto.comp (hz.prodMk_nhds hH)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn' using (scale_soft d l m n hn' (H n)).symm
end Clock.InIn
