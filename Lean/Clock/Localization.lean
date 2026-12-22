module
public import Clock.Moments
public import Clock.Amplitudes
/-! Obtain the hard response without supplying a triangle function. Only
a centered moment estimate and lower-order remainders are needed. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk

/-- A scaled SK extraction on each hard routing. -/
abbrev Family (l m p q r : ℝ) := ∀ n : ℝ, Extract (Δ (-(n*m))) (ix (n*l)) p q r

variable {l m p q r : ℝ} (L : Family l m p q r)
def moment (j : ℕ) : Wave := fun n => L n (fun a => a.moment j)
def slopeValue : Wave := fun n => L n Sample.Y

/-- No value of the third moment, its phase, or the response is specified. -/
def Localizes (W : Wave) : Prop :=
  (∀ n : ℝ, 0 < n → L n Sample.edge = 0 ∧ L n Sample.Q = W n) ∧
  Tendsto (fun n : ℝ => n*(moment L 2 n / W n)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℝ => moment L 3 n / W n) atTop (𝓝 0) ∧
  Tendsto (fun n : ℝ => (moment L 4 n - (l-m:ℝ)*n*moment L 3 n)/W n) atTop (𝓝 0)

def error (p q r l m : ℝ) (x y v u : ℂ) :=
  let a : ℂ := p+q
  let b : ℂ := 1-2*r
  3*a*(-((p:ℂ)^2+q^2)*x+(-I*p*q*a)*y) -
    2*a*dot p q r*x - 2*I*dot p q r*a^2*y -
    a*b*p*q*u - I*b*(l-m:ℝ)*((p:ℂ)^2+q^2)*v

set_option maxHeartbeats 1000000 in
lemma finite_balance (n : ℝ) (hs : p+q+r=1) :
    I * den l m r * n * slopeValue L n =
      -I*(1-(r:ℂ))*L n Sample.Q + error p q r l m (moment L 2 n) (moment L 3 n)
        (n*moment L 2 n) (moment L 4 n-(l-m:ℝ)*n*moment L 3 n) +
          2*((p:ℂ)+q)*L n Sample.edge := by
  obtain ⟨g,y,j⟩ := finite_test (L n)
  let a : ℂ := p+q
  have ha : a=1-r := by unfold a; exact_mod_cast (show p+q=1-r by linarith)
  have hb : 2*(dot p q r-p*q) = -(1-2*(r:ℂ)) := by
    unfold dot
    unfold a at ha
    linear_combination -((p:ℂ)+q+1-r)*ha
  have hd : (den l m r:ℂ) = 2*a*m+(1-2*r)*(l-m:ℝ) := by
    unfold den
    push_cast
    rw [ha]
    ring
  unfold slopeValue error moment
  dsimp only
  rw [hd,← ha, y]
  rw [j,y] at g
  unfold Δ ix at g
  push_cast at g ⊢
  unfold a
  linear_combination (norm := ring1!) -2*((p:ℂ)+q)*g +
    ((p:ℂ)+q)*p*q*L n (fun x => x.moment 4)*hb -
    ((p:ℂ)+q)*(1-2*r)*(l-m)*n*p*q*L n (fun x => x.moment 3)*I_sq

lemma balance (n : ℝ) (hs : p+q+r=1) (he : L n Sample.edge = 0) :
    I * den l m r * n * slopeValue L n =
      -I*(1-(r:ℂ))*L n Sample.Q + error p q r l m (moment L 2 n) (moment L 3 n)
        (n*moment L 2 n) (moment L 4 n-(l-m:ℝ)*n*moment L 3 n) := by
  simpa only [he,mul_zero,add_zero] using finite_balance L n hs

lemma localized (W : Wave) (h : Localizes L W) (hs : p+q+r=1)
    (hr : 2*r ≤ 1) (hm : 0 < m) (hl : m < l)
    (hw : ∀ᶠ n in atTop, W n ≠ 0) :
    Tendsto (fun n : ℝ => n*(slopeValue L n/W n)) atTop
      (𝓝 (-↑((1-r)/den l m r))) := by
  obtain ⟨he,hv,hy,hu⟩ := h
  have hx : Tendsto (fun n => moment L 2 n/W n) atTop (𝓝 0) := by
    have k := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.mul hv
    rw [ofReal_zero, zero_mul] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [ofReal_inv,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hn.ne')]
  have e : Tendsto (fun n : ℝ => error p q r l m (moment L 2 n/W n) (moment L 3 n/W n)
      (n*(moment L 2 n/W n)) ((moment L 4 n-(l-m:ℝ)*n*moment L 3 n)/W n))
      atTop (𝓝 0) := by
    let a : ℂ := p+q
    let b : ℂ := 1-2*r
    have k := (((((hx.const_mul (-((p:ℂ)^2+q^2))).add (hy.const_mul (-I*p*q*a))).const_mul
      (3*a)).sub (hx.const_mul (2*a*dot p q r))).sub (hy.const_mul
      (2*I*dot p q r*a^2))).sub (hu.const_mul (a*b*p*q))
    simpa only [error,a,b,mul_zero,add_zero,sub_zero] using k.sub
      (hv.const_mul (I*b*(l-m:ℝ)*((p:ℂ)^2+q^2)))
  have hd := ofReal_ne_zero.mpr (by unfold den; nlinarith : den l m r ≠ 0)
  have k := (e.const_add (-I*(1-(r:ℂ)))).div_const (I*den l m r)
  rw [add_zero,show -I*(1-(r:ℂ))/(I*den l m r) = -↑((1-r)/den l m r) by
    push_cast;field_simp] at k
  apply k.congr'
  filter_upwards [hw,eventually_gt_atTop 0] with n hn hn'
  have b := balance L n hs (he n hn').1
  rw [(he n hn').2] at b
  apply (div_eq_iff (mul_ne_zero I_ne_zero hd)).mpr
  unfold error at b ⊢
  field_simp
  linear_combination -b
end Clock.Bulk
