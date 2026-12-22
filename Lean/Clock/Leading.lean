module
public import Clock.Base

/-! Leading diagram weights after extracting common kinematic and phase factors.
l=λ, m=μ, d=1−c. No cancellation of a factor c or of an oscillatory function. -/
@[expose] public noncomputable section
namespace Clock
def direct (d l m : ℝ) := 1+d*(l-m)/(l+m)
def mixed (d l m : ℝ) := -2*d*l/m+2*d^2*l^2/(m*(l+m))
def original (d l m : ℝ) := (1-d)*(l-m)/(l+m)
def insertion (d l m : ℝ) := 2*l/m-2*(1-d)*l^2/(m*(l-m))
def amplitude (d l m : ℝ) := (1-d)*(1-2*d*l^2/(m*(l+m)))
def graphs (a b : ℝ) := a^2+2*a*b+b^2

variable {l m : ℝ}
lemma both_bases (d : ℝ) (hl : m < l) (hm : 0 < m) :
    graphs (direct d l m) (mixed d l m) = amplitude d l m ^ 2 ∧
    graphs (original d l m) (original d l m * insertion d l m) = amplitude d l m ^ 2 ∧
    direct 1 l m + mixed 1 l m = 0 := by
  have hp : 0 < l+m := by linarith
  have hn := sub_pos.mpr hl
  have sq (a b : ℝ) : graphs a b = (a+b)^2 := by unfold graphs; ring
  have rot (x : ℝ) : direct x l m + mixed x l m = amplitude x l m := by
    unfold direct mixed amplitude
    field_simp
    ring
  have orig : original d l m + original d l m * insertion d l m = -amplitude d l m := by
    unfold original insertion amplitude
    field_simp
    ring
  rw [sq, rot, sq, orig, neg_sq, rot]
  simp [amplitude]

def den (l m r : ℝ) := l+m-2*l*r
def tri (f : ℝ → ℝ) (r t u : ℝ) := f r + f t + f u
def shape (l m : ℝ) := tri (fun x => x*(1-2*x)/den l m x)
def A (l m : ℝ) := tri (fun x => (1-2*x)/den l m x)
def B (l m : ℝ) := tri (fun x => (1-x)/den l m x)

def softWeights (d l m r t u : ℝ) :=
  let b := -d*l/m*(3+d*(l-m)/(l+m))
  let e := d*(l-m)*(d/(l+m)+(1-d)*A l m r t u)
  let k := 2*d^2*l^2/m*(2*d/(l+m)+(1-d)*B l m r t u)
  (1-d)*(1+b+e+k)

def total (d l m S : ℝ) := (1-d)^2*(
  2*d*l*(l-m)/(l+m)*(1-d*l^2/m^2)*S+(1-d*l/m)*(1-2*d*l^2/(m*(l+m))))

lemma triangle (d r t u : ℝ) (hl : m < l) (hm : 0 < m)
    (hs : r+t+u = 1) (hr : 2*r ≤ 1) (ht : 2*t ≤ 1) (hu : 2*u ≤ 1) :
    softWeights d l m r t u = total d l m (shape l m r t u) := by
  have hp : 0 < l+m := by linarith
  have pos (x : ℝ) (hx : 2*x ≤ 1) : 0 < den l m x := by
    unfold den
    nlinarith
  have e (x : ℝ) (hx : 2*x ≤ 1) :
      (l+m)*((1-2*x)/den l m x) = 1-2*x+2*l*(x*(1-2*x)/den l m x) := by
    have := pos x hx
    field_simp
    unfold den
    ring
  have f (x : ℝ) (hx : 2*x ≤ 1) :
      m*((1-x)/den l m x-(1-2*x)/den l m x) = x-l*(x*(1-2*x)/den l m x) := by
    have := pos x hx
    field_simp
    unfold den
    ring
  have ha : A l m r t u = (1+2*l*shape l m r t u)/(l+m) := by
    apply (eq_div_iff hp.ne').mpr
    unfold A shape tri
    linear_combination e r hr + e t ht + e u hu - 2*hs
  have hb : B l m r t u = A l m r t u + (1-l*shape l m r t u)/m := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hm.ne']
    unfold B A shape tri
    linear_combination f r hr + f t ht + f u hu + hs
  simp only [softWeights,total,hb,ha]
  generalize shape l m r t u = S
  field_simp
  ring

lemma equilateral (d : ℝ) (hl : m < l) (hm : 0 < m) :
    softWeights d l m (1/3) (1/3) (1/3) = (1-d)^2*
      (1-d*l*(3*l+5*m)/(m*(l+m*3))+8*d^2*l^3/(m*(l+m)*(l+m*3))) := by
  have hp : 0 < l+m := by linarith
  have hq : 0 < l+m*3 := by linarith
  have hs : shape l m (1/3) (1/3) (1/3) = 1/(l+m*3) := by
    unfold shape tri den
    have : 0 < l+m-2*l*(1/3) := by linarith
    field_simp [hq.ne']
    ring
  rw [triangle d _ _ _ hl hm (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs]
  unfold total
  field_simp [hq.ne']
  ring

/-- The hard saddle has a one-sided error bound valid even at finite P. -/
lemma saddles {P x y : ℝ} (hm : 0 < m) (hl : m < l) (hp : 0 < P) (hx : 0 ≤ x)
    (hard : l = P*x+Real.sqrt (x^2+m^2)) (soft : l = y+Real.sqrt (y^2+m^2)) :
    y = (l^2-m^2)/(2*l) ∧
    0 ≤ (l-m)/P-x ∧ (l-m)/P-x ≤ (l-m)^2/(2*m*P^3) := by
  have h : 0 < l := hm.trans hl
  constructor
  · have hy : l-y = Real.sqrt (y^2+m^2) := by linarith
    have hsq := Real.sq_sqrt (show 0 ≤ y^2+m^2 by positivity)
    rw [← hy] at hsq
    apply (eq_div_iff (by positivity : 2*l ≠ 0)).mpr
    nlinarith
  have he := Real.sq_sqrt (show 0 ≤ x^2+m^2 by positivity)
  have hge : m ≤ Real.sqrt (x^2+m^2) := by
    nlinarith [Real.sqrt_nonneg (x^2+m^2),sq_nonneg x]
  have hpx : P*x ≤ l-m := by linarith
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  · have e : 2*m*(l-m-P*x) ≤ x^2 := by
      rw [hard]
      nlinarith [sq_nonneg (Real.sqrt (x^2+m^2)-m)]
    have b := mul_le_mul_of_nonneg_left e (sq_nonneg P)
    have c := pow_le_pow_left₀ (mul_nonneg hp.le hx) hpx 2
    field_simp
    nlinarith only [b,c]
end Clock
