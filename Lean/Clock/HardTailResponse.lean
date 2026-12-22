module
public import Clock.HardTailGauge
/-! The one-leg response follows from the energy equation and the derivative
of its physical moment at the evaluation point. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn

def pref (w p q r : ℝ) := 2*Complex.sinh (angle w)*Complex.Gamma (s w+2)/((r:ℂ)*p*q)
def responseY (p q : ℝ) (X Z : ℂ) := (-((p:ℂ)^2+q^2))*X+(-I*p*q*(p+q))*Z

variable {l m p q r w a : ℝ}

private lemma pref_normal (w p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    pref w p q r * ((r:ℂ)*p*q) * shapeTerm w r p q = Q w r p q := by
  unfold pref
  rw [div_mul_cancel₀ _ (by exact_mod_cast (show r*p*q ≠ 0 by positivity)),show s w+2=1/2+ix w by unfold s;ring]
  rfl

theorem pref_limit (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (∀ᶠ n : ℝ in atTop, pref (n*w) p q r ≠ 0) ∧
    Tendsto (fun n : ℝ => n*pref (n*w) p q r/Q (n*w) r p q)
      atTop (𝓝 (1/((r:ℂ)*p*q*ix w))) := by
  have nz : ∀ᶠ n : ℝ in atTop, pref (n*w) p q r ≠ 0 := by
    filter_upwards [(BD.q_limit w hw r p q).eventually
      (lt_mem_nhds (by positivity : 0 < 2*Real.pi*w^2))] with n hn
    intro hz
    rw [← pref_normal _ _ _ _ hp hq hr,hz] at hn
    simp at hn
  refine ⟨nz,?_⟩
  have k : (r:ℂ)*p*q*ix w ≠ 0 := mul_ne_zero (by exact_mod_cast (show r*p*q ≠ 0 by positivity)) (by simp [ix,hw.ne'])
  apply ((tendsto_const_nhds (x := (1:ℂ))).div
    ((SK.scaled_shape w hw p q r).const_mul ((r:ℂ)*p*q)) k).congr'
  filter_upwards [nz,eventually_gt_atTop 0] with n h hn
  rw [← pref_normal _ _ _ _ hp hq hr]
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

lemma limit_s (hw : 0 < w) :
    Tendsto (fun n : ℝ => 1/s (n*w)) atTop (𝓝 0) := by
  have d : Tendsto (fun n : ℝ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have e := d.div ((d.const_mul (3/2:ℂ)).const_sub (ix w))
    (by simp [ix,hw.ne'])
  rw [zero_div] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne := ofReal_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply]
  rw [show ix w-3/2*(n:ℂ)⁻¹=s (n*w)/n by unfold s ix;push_cast;field_simp]
  rw [div_div_eq_mul_div,inv_mul_cancel₀ ne]

def Endpoint (m w r a n : ℝ) (B X Z : ℂ) : Prop :=
  P r a*(-I*Z) + (2*(a:ℂ)^2*Δ (-(n*m))-((a:ℂ)^2-r^2))*X =
    -I*B*((a:ℂ)+r)^(-s (n*w))*(1/s (n*w)+A r a)

private lemma finite_Z (m w r a n : ℝ) (B Z X : ℂ)
    (hr : 0 < r) (ha : r < a) (hs : a+r=1) (hn : 0 < n)
    (e : Endpoint m w r a n B X Z) (hb : B ≠ 0) :
    (-I*(1/s (n*w)+A r a) -
      (2*(a:ℂ)^2*(3/2*(n:ℂ)⁻¹-I*m)-((a:ℂ)^2-r^2)*(n:ℂ)⁻¹)*
        (n*X/B))/(-I*P r a) = Z/B := by
  unfold Endpoint at e
  have k : (a:ℂ)+r = 1 := by exact_mod_cast hs
  rw [k,one_cpow,mul_one] at e
  have hp : (P r a:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (hr.trans ha) (sub_pos.mpr (by nlinarith))).ne'
  have hn' := ofReal_ne_zero.mpr hn.ne'
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hp)).mpr
  unfold Δ ix at e
  push_cast at e
  field_simp
  linear_combination -e

private lemma limit_Z (hm : 0 < m) (hw : 0 < w) (hr : 0 < r)
    (ha : r < a) (hs : a+r=1)
    (B X Z : Wave) (hb : ∀ᶠ n in atTop, B n ≠ 0)
    (t : Tendsto (fun n => n*X n/B n) atTop (𝓝 (principal m w r a)))
    (h : ∀ n : ℝ, 0 < n → Endpoint m w r a n (B n) (X n) (Z n)) :
    Tendsto (fun n : ℝ => Z n/B n) atTop (𝓝 ((r:ℂ)*w*a/D m w r a)) ∧
    Tendsto (fun n : ℝ => X n/B n) atTop (𝓝 0) := by
  have invN : Tendsto (fun n : ℝ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have s := (((invN.const_mul (3/2:ℂ)).sub_const (I*m)).const_mul (2*(a:ℂ)^2)).sub
    (invN.const_mul ((a:ℂ)^2-r^2))
  have z := ((((limit_s hw).add_const (A r a:ℂ)).const_mul (-I)).sub
    (s.mul t)).div_const (-I*P r a)
  have u := invN.mul t
  simp only [mul_zero,sub_zero,zero_sub,zero_add,zero_mul] at z u
  constructor
  · have e : (-I*A r a-2*(a:ℂ)^2* -(I*m)*principal m w r a)/(-I*P r a) =
        (r:ℂ)*w*a/D m w r a := by
      have hd := ofReal_ne_zero.mpr (D_pos hm hw hr ha.le).ne'
      have hp : (P r a:ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (mul_pos (hr.trans ha) (sub_pos.mpr (by nlinarith))).ne'
      unfold principal A
      rw [hs]
      field_simp
      unfold D P
      push_cast
      have e : (a:ℂ)+r=1 := by exact_mod_cast hs
      linear_combination (r:ℂ)*w*a^2*(r-a)*e
    rw [e] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0,hb] with n hn hnB
    exact finite_Z m w r a n (B n) (Z n) (X n) hr ha hs hn (h n hn) hnB
  · apply u.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' := ofReal_ne_zero.mpr hn.ne'
    field_simp

theorem endpoint_limit (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ht : 2*r < 1) (hm : 0 < m) (hl : m < l)
    (X Z : Wave)
    (t : Tendsto (fun n => n*X n/pref (n*(l-m)) p q r) atTop (𝓝 (principal m (l-m) r (p+q))))
    (h : ∀ n : ℝ, 0 < n → Endpoint m (l-m) r (p+q) n (pref (n*(l-m)) p q r) (X n) (Z n)) :
    Tendsto (fun n : ℝ => n*(responseY p q (X n) (Z n)/Q (n*l-n*m) r p q))
      atTop (𝓝 (-↑((1-r)/den l m r))) := by
  have hw := sub_pos.mpr hl
  have ha : r < p+q := by linarith
  obtain ⟨hb,b⟩ := pref_limit hw hp hq hr
  obtain ⟨z,u⟩ := limit_Z hm hw hr ha hs _ X Z hb t h
  have g := b.mul ((u.const_mul (-((p:ℂ)^2+q^2))).add (z.const_mul (-I*p*q*(p+q))))
  rw [mul_zero,zero_add] at g
  have v : D m (l-m) r (p+q) = (p+q)*den l m r := by
    unfold D den
    linear_combination (p+q)*(l+m)*hs
  have ah : (p:ℂ)+q=1-r := by exact_mod_cast (show p+q=1-r by linarith)
  have hn : ((p+q:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (add_pos hp hq).ne'
  have k : 1/((r:ℂ)*p*q*ix (l-m)) * (-I*p*q*(p+q)*((r:ℂ)*(l-m:ℝ)*(p+q:ℝ) /
      D m (l-m) r (p+q))) = -↑((1-r)/den l m r) := by
    rw [v,ofReal_mul,ofReal_div,ofReal_sub 1 r,ofReal_one,← ah]
    unfold ix
    have a := ofReal_ne_zero.mpr hp.ne'
    have c := ofReal_ne_zero.mpr hq.ne'
    have e := ofReal_ne_zero.mpr hr.ne'
    have f := ofReal_ne_zero.mpr hw.ne'
    field_simp
  rw [k] at g
  apply g.congr'
  filter_upwards [hb] with n hnB
  rw [← mul_sub]
  unfold responseY
  field_simp

/-- The large-frequency response for every strictly interior hard routing.
The hypotheses are the energy equation at fixed n and the derivative
identifying the cubic moment. -/
theorem response_limit (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ht : 2*r < 1) (hm : 0 < m) (hl : m < l)
    (M : ℝ → Wave) (Z : Wave)
    (h : ∀ n : ℝ, 0 < n → Raw m (l-m) r (p+q) n (pref (n*(l-m)) p q r) (M n))
    (d : ∀ n : ℝ, 0 < n → HasDerivAt (M n) (-I*Z n) (p+q)) :
    Tendsto (fun n : ℝ => n*(responseY p q (M n (p+q)) (Z n)/Q (n*l-n*m) r p q))
      atTop (𝓝 (-↑((1-r)/den l m r))) := by
  have hw := sub_pos.mpr hl
  have ha : r < p+q := by linarith
  have hb := (pref_limit hw hp hq hr).1
  apply endpoint_limit hp hq hr hs ht hm hl (fun n => M n (p+q)) Z
    (leading_raw hm hw hr ha.le hs _ M hb ((eventually_gt_atTop 0).mono h))
  intro n hn
  have e := (h n hn _ (right_mem_Icc.mpr ha.le)).2
  rw [(d n hn).deriv] at e
  exact e

end Clock.Bulk.Energy
