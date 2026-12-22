module
public import Clock.Moduli
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD
lemma damp {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℝ => decay (n*x)^2) atTop (𝓝 0) := by
  simpa using (decay_zero.comp (tendsto_id.atTop_mul_const hx)).pow 2
lemma scaledD (x : ℝ) :
    Tendsto (fun n : ℝ => D (n*x)/n^2) atTop (𝓝 (x^2)) := by
  have e := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (9/4) |>.const_add (x^2)
  norm_num at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold D
  field_simp

lemma suppression (l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => normSq (g (n*l) (n*m) (n*m)/g (n*l) (n*m) (-(n*m))) /
      decay (n*m)^2) atTop (𝓝 1) := by
  have e := ((damp (sub_pos.mpr hl)).const_add 1).div
    ((damp (show 0 < l+m by linarith)).const_add 1) (by norm_num)
  norm_num at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨p,q⟩ := quotient _ _ (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
  simp only [Pi.div_apply,p,q,mul_sub,mul_add]

def G (l m : ℝ) := Real.pi*l/(2*m)/((l+m)^2*(l-m)^2)
lemma g_limit (l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => n^4*normSq (g (n*l) (n*m) (-(n*m)))) atTop (𝓝 (G l m)) := by
  have hp : 0 < l+m := by linarith
  have hn := sub_pos.mpr hl
  have e := (((damp (hm.trans hl)).const_sub 1).const_mul (Real.pi*l/(2*m))).div
    (((((damp hm).const_sub 1).mul ((damp hn).const_add 1)).mul
    (scaledD (l+m))).mul (scaledD (l-m))) (by simp [hp.ne',hn.ne'])
  simp only [sub_zero,add_zero,one_mul,mul_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  rw [minus_scaled _ _ (mul_pos h (hm.trans hl)) (mul_pos h hm)]
  simp only [Pi.div_apply,mul_add,mul_sub]
  field_simp

lemma q_limit (w : ℝ) (hw : 0 < w) (r t u : ℂ) :
    Tendsto (fun n : ℝ => normSq (Q (n*w) r t u)/n^2) atTop (𝓝 (2*Real.pi*w^2)) := by
  let f := fun x : ℝ => ix w + (x:ℂ)*(1/2+(1/r+1/t+1/u)) +
    (x:ℂ)^2/(ix w-3/2*x)*(1/(r*t*u))
  have hn : ix w-3/2*(↑(0:ℝ):ℂ) ≠ 0 := by simp [ix,hw.ne']
  have hc : ContinuousAt f 0 := by unfold f;fun_prop (disch := exact hn)
  have h : Tendsto (fun n : ℝ => (↑n:ℂ)⁻¹*InIn.shapeTerm (n*w) r t u)
      atTop (𝓝 (ix w)) := by
    have e := hc.tendsto.comp tendsto_inv_atTop_zero
    rw [show f 0=ix w by simp [f]] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n h
    simp only [Function.comp_apply,f,InIn.shapeTerm,s,ix,ofReal_inv,ofReal_mul]
    rw [show (w:ℂ)*I-3/2*(n:ℂ)⁻¹ = ((n:ℂ)*w*I-3/2)*(n:ℂ)⁻¹ by field_simp [ofReal_ne_zero.mpr h.ne']]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    field_simp [ofReal_ne_zero.mpr h.ne']
    ring
  have v := (continuous_normSq.continuousAt.tendsto.comp h).const_mul (2*Real.pi)
  rw [show normSq (ix w)=w^2 by simp [ix,sq]] at v
  apply v.congr'
  filter_upwards with n
  simp only [Function.comp_apply,mod_Q,normSq_mul,normSq_inv,normSq_ofReal]
  simp only [div_eq_mul_inv,sq]
  ring

def four (l m : ℝ) (r t u : ℂ) := g l m (-m)*Q (l-m) r t u
def three (d l m : ℝ) :=
  (1-(d:ℂ))*g l m (-m)*V d (ix l) (Δ (-m))*(sk (l-m)*J (l-m))

lemma four_limit (l m : ℝ) (hm : 0 < m) (hl : m < l) (r t u : ℂ) :
    Tendsto (fun n : ℝ => n^2*normSq (four (n*l) (n*m) r t u)) atTop
      (𝓝 (Real.pi^2*l/(m*(l+m)^2))) := by
  have e := (g_limit l m hm hl).mul (q_limit _ (sub_pos.mpr hl) r t u)
  rw [show G l m*(2*Real.pi*(l-m)^2)=Real.pi^2*l/(m*(l+m)^2) by
    unfold G;field_simp [(sub_pos.mpr hl).ne']] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [four,normSq_mul,mul_sub]
  field_simp

lemma three_limit (d l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => n^4*normSq (three d (n*l) (n*m))) atTop
      (𝓝 ((1-d)^2*amplitude d l m^2*Real.pi^2*l/(16*m*(l^2-m^2)^2))) := by
  have v := continuous_normSq.continuousAt.tendsto.comp (vertexLimit d l m hm hl)
  have p : Tendsto (fun n : ℝ => n*(l-m)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hl)
  have e := (((g_limit l m hm hl).const_mul ((1-d)^2)).mul v).mul
    ((ratio_limit.comp p).const_mul (Real.pi/8))
  rw [normSq_ofReal,show (1-d)^2*G l m*(amplitude d l m*amplitude d l m)*(Real.pi/8*1) =
    (1-d)^2*amplitude d l m^2*Real.pi^2*l/(16*m*(l^2-m^2)^2) by
      rw [sq_sub_sq];unfold G;field_simp [(sub_pos.mpr hl).ne', (show 0 < l+m by linarith).ne'];ring] at e
  apply e.congr'
  filter_upwards with n
  have a : normSq (1-(d:ℂ)) = (1-d)^2 := by rw [← ofReal_one,← ofReal_sub,normSq_ofReal,sq]
  simp only [three, normSq_mul _ (sk _ * J _),mod_sk,Function.comp_apply,mul_sub]
  simp only [normSq_mul,a]
  ring

lemma frequency_ratio (c l m : ℝ) (hc : c ≠ 0) (hm : 0 < m) (hl : m < l) (r t u : ℂ) :
    Tendsto (fun n : ℝ => normSq (((c:ℂ)*g (n*l) (n*m) (n*m)*Q (n*l+n*m) r t u) /
      ((c:ℂ)*four (n*l) (n*m) r t u))/decay (n*m)^2) atTop (𝓝 (((l+m)/(l-m))^2)) := by
  have ne := (sub_pos.mpr hl).ne'
  have e := (suppression l m hm hl).mul
    ((q_limit _ (show 0 < l+m by linarith) r t u).div (q_limit _ (sub_pos.mpr hl) r t u)
      (by simp [ne,Real.pi_ne_zero]))
  rw [show 1*(2*Real.pi*(l+m)^2/(2*Real.pi*(l-m)^2))=((l+m)/(l-m))^2 by
    field_simp [Real.pi_ne_zero]] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,mul_add,mul_sub,four,normSq_div,normSq_mul,normSq_ofReal]
  field_simp

open InIn in
lemma total_limit (d l m r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hs : r+t+u = 1) (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1)
    (H : Wave) (hH : Tendsto (fun n : ℝ => n*H n) atTop (𝓝 (2*ix (response l m r t u)))) :
    Tendsto (fun n : ℝ =>
      let q := Q (n*l-n*m) r t u
      n^2*normSq (softResult d (ix (n*l)) (Δ (-(n*m))) (g (n*l) (n*m) (-(n*m))) q (q*H n)))
      atTop (𝓝 (Real.pi^2*l/(m*(l+m)^2)*total d l m (shape l m r t u)^2)) := by
  have e := (four_limit l m hm hl r t u).mul
    (continuous_normSq.continuousAt.tendsto.comp (soft_asymptotic d l m r t u hl hm hs hr ht hu H hH))
  rw [normSq_ofReal,← sq] at e
  apply e.congr'
  filter_upwards with n
  simp only [four,Function.comp_apply,mul_assoc,← normSq_mul]
  congr 2
  unfold softResult
  ring

/- Only the limit of the quotient is assumed. Eventual nonvanishing of Q
is a consequence of the hard integral, even for triangles with equal sides. -/
open InIn in
lemma response_limit (d l m r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hs : r+t+u = 1) (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1)
    (A : Wave) (hA : Tendsto (fun n : ℝ => n*(A n/Q (n*l-n*m) r t u))
      atTop (𝓝 (2*ix (response l m r t u)))) :
    Tendsto (fun n : ℝ =>
      n^2*normSq (softResult d (ix (n*l)) (Δ (-(n*m))) (g (n*l) (n*m) (-(n*m)))
        (Q (n*l-n*m) r t u) (A n)))
      atTop (𝓝 (Real.pi^2*l/(m*(l+m)^2)*total d l m (shape l m r t u)^2)) := by
  apply (total_limit d l m r t u hl hm hs hr ht hu
    (fun n => A n/Q (n*l-n*m) r t u) hA).congr'
  have hw := sub_pos.mpr hl
  filter_upwards [(q_limit _ hw r t u).eventually (lt_mem_nhds (by positivity :
    0 < 2*Real.pi*(l-m)^2))] with n hn
  have he : Q (n*l-n*m) r t u ≠ 0 := by
    intro h
    simp [mul_sub,h] at hn
  simp only [mul_div_cancel₀ _ he]
end Clock.BD
