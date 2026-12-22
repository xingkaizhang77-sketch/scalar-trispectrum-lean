module
public import Clock.Localization
/-! Recover the third moment from the tested equation, and identify
precisely which estimate determines the single-leg response. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
variable {l m p q r : ℝ} (L : Family l m p q r) (W : Wave)
/-- The two remaining asymptotic estimates, with the physical projection
conditions kept explicit. -/
def TwoMoments : Prop :=
  (∀ n : ℝ, 0 < n → L n Sample.edge = 0 ∧ L n Sample.Q = W n) ∧
  Tendsto (fun n : ℝ => n*(Bulk.moment L 2 n / W n)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℝ => (Bulk.moment L 4 n - (l-m:ℝ)*n*Bulk.moment L 3 n)/W n) atTop (𝓝 0)

private def a₂ (p q : ℝ) : ℂ := -((p:ℂ)^2+q^2)
private def a₃ (p q : ℝ) : ℂ := -I*p*q*(p+q)
private def b₂ (p q r : ℝ) := -dot p q r
private def b₃ (p q r : ℝ) := -I*dot p q r*(p+q)
private def b₄ (p q r : ℝ) := (dot p q r-p*q)*p*q

private def coeff (p q r l m : ℝ) (x : ℂ) : ℂ :=
  b₃ p q r*x+b₄ p q r*(l-m:ℝ)+(3/2*x-ix m)*a₃ p q

private def rem (p q r m : ℝ) (x y u : ℂ) : ℂ :=
  I/2*x - b₂ p q r*x*y - b₄ p q r*x*u - (3/2*x-ix m)*a₂ p q*y

private lemma coeff_zero (hs : p+q+r=1) :
    coeff p q r l m 0 = -(p:ℂ)*q*den l m r/2 := by
  have e : (p:ℂ)+q+r=1 := by exact_mod_cast hs
  unfold coeff a₃ b₄ dot den ix
  push_cast
  linear_combination -((p:ℂ)*q/2)*((l-m)*(p+q+1-r)+2*m)*e +
    (p:ℂ)*q*m*(p+q)*I_sq

private lemma solve_aux (p q r l m n : ℝ) (x y z w : ℂ) (hn : 0 < n) (hw : w ≠ 0)
    (g : b₂ p q r*x + b₃ p q r*y + b₄ p q r*z =
      I/2*w-Δ (-(n*m))*(a₂ p q*x+a₃ p q*y)) :
    coeff p q r l m (n:ℂ)⁻¹*(y/w) =
      rem p q r m (n:ℂ)⁻¹ (x/w) ((z-(l-m:ℝ)*n*y)/w) := by
  have hn' := ofReal_ne_zero.mpr hn.ne'
  unfold coeff rem
  unfold Δ ix at g
  unfold ix
  push_cast at g ⊢
  field_simp
  linear_combination 2*g

private lemma solve_moment {n : ℝ} (hn : 0 < n) (hw : W n ≠ 0)
    (he : L n Sample.edge = 0 ∧ L n Sample.Q = W n) :
    coeff p q r l m (n:ℂ)⁻¹*(Bulk.moment L 3 n/W n) =
      rem p q r m (n:ℂ)⁻¹ (Bulk.moment L 2 n/W n)
        ((Bulk.moment L 4 n-(l-m:ℝ)*n*Bulk.moment L 3 n)/W n) := by
  obtain ⟨g,y,j⟩ := projected_test (L n) he.1
  rw [j,y,he.2] at g
  exact solve_aux p q r l m n _ _ _ _ hn hw g

/-- No rate for the third moment is assumed. Dividing the tested equation
by n W makes its coefficient converge to −p q (λ + μ − 2λr) / 2. -/
theorem two_iff (hp : 0 < p) (hq : 0 < q) (hs : p+q+r=1)
    (hr : 2*r ≤ 1) (hm : 0 < m) (hl : m < l) (hw : ∀ᶠ n in atTop, W n ≠ 0) :
    TwoMoments L W ↔ Localizes L W := by
  refine ⟨?_, fun ⟨e,x,_,u⟩ => ⟨e,x,u⟩⟩
  rintro ⟨e,hx,hu⟩
  refine ⟨e,hx,?_,hu⟩
  have hi : Tendsto (fun n : ℝ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hy : Tendsto (fun n => Bulk.moment L 2 n/W n) atTop (𝓝 0) := by
    have k := hi.mul hx
    rw [zero_mul] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hn.ne')]
  have hd : coeff p q r l m 0 ≠ 0 := by
    rw [coeff_zero hs]
    have h : den l m r ≠ 0 := by unfold den;nlinarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hp.ne'))
      (ofReal_ne_zero.mpr hq.ne')) (ofReal_ne_zero.mpr h)) (by norm_num)
  have hc : Tendsto (fun n : ℝ => coeff p q r l m (n:ℂ)⁻¹) atTop
      (𝓝 (coeff p q r l m 0)) := by
    exact ((hi.const_mul (b₃ p q r)).add_const (b₄ p q r*(l-m:ℝ))).add
      (((hi.const_mul (3/2:ℂ)).sub_const (ix m)).mul_const (a₃ p q))
  have hr' := (((hi.const_mul (I/2)).sub ((hi.const_mul (b₂ p q r)).mul hy)).sub
    ((hi.const_mul (b₄ p q r)).mul hu)).sub
    ((((hi.const_mul (3/2:ℂ)).sub_const (ix m)).mul_const (a₂ p q)).mul hy)
  have k := hr'.div hc hd
  simp only [mul_zero,sub_zero,zero_div] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0,hw,hc.eventually_ne hd] with n hn hW hC
  exact (div_eq_iff hC).mpr ((solve_moment L W hn hW (e n hn)).symm.trans (mul_comm _ _))

/-- For an interior routing the centered estimate carries exactly the
one-leg response, once the lower moment is controlled. -/
theorem centered_iff_response (hp : 0 < p) (hq : 0 < q) (hs : p+q+r=1)
    (hr : 2*r < 1) (hm : 0 < m) (hl : m < l) (hw : ∀ᶠ n in atTop, W n ≠ 0)
    (he : ∀ n : ℝ, 0 < n → L n Sample.edge = 0 ∧ L n Sample.Q = W n)
    (hx : Tendsto (fun n : ℝ => n*(Bulk.moment L 2 n / W n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℝ => (Bulk.moment L 4 n - (l-m:ℝ)*n*Bulk.moment L 3 n)/W n)
      atTop (𝓝 0) ↔
    Tendsto (fun n : ℝ => n*(slopeValue L n/W n)) atTop (𝓝 (-↑((1-r)/den l m r))) := by
  constructor
  · exact fun hu => localized L W ((two_iff L W hp hq hs hr.le hm hl hw).mp ⟨he,hx,hu⟩)
      hs hr.le hm hl hw
  intro h
  have unscale (f : ℝ → ℂ) (v : ℂ)
      (k : Tendsto (fun n : ℝ => n * f n) atTop (𝓝 v)) : Tendsto f atTop (𝓝 0) := by
    have h' := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.mul k
    rw [ofReal_zero, zero_mul] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hn.ne')]
  have x := unscale _ _ hx
  have y : Tendsto (fun n => Bulk.moment L 3 n/W n) atTop (𝓝 0) := by
    have h3 : a₃ p q ≠ 0 := by
      have e : (p:ℂ)+q ≠ 0 := by exact_mod_cast (add_pos hp hq).ne'
      unfold a₃
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
        (ofReal_ne_zero.mpr hp.ne')) (ofReal_ne_zero.mpr hq.ne')) e
    have k := ((unscale _ _ h).sub (x.const_mul (a₂ p q))).div_const (a₃ p q)
    simp only [mul_zero, sub_zero, zero_div] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply (div_eq_iff h3).mpr
    unfold slopeValue Bulk.moment a₂ a₃
    rw [(projected_test (L n) (he n hn).1).2.1]
    ring
  let a : ℂ := p+q
  let b : ℂ := 1-2*r
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (add_pos hp hq).ne'
  have hb : b ≠ 0 := by unfold b; exact_mod_cast (sub_pos.mpr hr).ne'
  have hd : (den l m r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by unfold den; nlinarith)
  have hc := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (ofReal_ne_zero.mpr hp.ne'))
    (ofReal_ne_zero.mpr hq.ne')
  have e := (((((x.const_mul (a₂ p q)).add (y.const_mul (a₃ p q))).const_mul (3*a)
    |>.sub (x.const_mul (2*a*dot p q r))).sub (y.const_mul (2*I*dot p q r*a^2))).sub
    (hx.const_mul (I*b*(l-m:ℝ)*((p:ℂ)^2+q^2)))).sub
    ((h.const_mul (I*den l m r)).add_const (I*(1-(r:ℂ))))
  have k := e.div_const (a*b*p*q)
  simp only [mul_zero, add_zero, sub_zero, ofReal_div, ofReal_sub, ofReal_one] at k
  rw [show I*den l m r * -((1-(r:ℂ))/den l m r) + I*(1-r) = 0 by field_simp; ring,
    sub_zero, zero_div] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0, hw] with n hn hw'
  apply (div_eq_iff hc).mpr
  have f := balance L n hs (he n hn).1
  rw [(he n hn).2] at f
  unfold Clock.Bulk.error at f
  dsimp only [a,b,a₂,a₃]
  field_simp
  push_cast at f ⊢
  linear_combination -f

end Clock.Bulk
