module
public import Clock.Mixed
public import Clock.Vertices
/-! Bulk identities for one hard time, before the SK sum. All cutoffs are
finite and negative. Every subtraction below is an explicit endpoint flux. -/
open Complex Set MeasureTheory
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

structure Window (z t : ℂ) where
  a : ℝ
  b : ℝ
  ha : a < 0
  hb : b < 0
  S : Wave
  P : Wave
  soft : ∀ x : ℝ, x < 0 → HasDerivAt S (z*S x/x) x
  phase : ∀ x : ℝ, x < 0 → HasDerivAt P (t*P x/x) x

structure Leg where
  k : ℂ
  f : Wave
  v : Wave
  free : Free k 0 f v

def vel (v : Wave) : Wave := fun x => -(x:ℂ)*v x

/-- Move one cosmic derivative off a closed product. -/
def move (z t q : ℂ) := -(3-z-t)*q
/-- Collapse the ordered heavy line against a light leg. -/
def pinch (z q : ℂ) := -q/(2*z)
/-- Move the two derivatives in the neutral quartic. -/
def split (z source slope : ℂ) := -source/2-z*slope

variable {z t : ℂ} (w : Window z t)
def Window.edge (w : Window z t) (f : Wave) := f w.b - f w.a
def Window.avg (w : Window z t) (f : Wave) := ∫ x in w.a..w.b, rhs w.S f w.P x
def Window.surf (w : Window z t) (f : Wave) :=
  w.edge (fun x => (-1/(x:ℂ))^3*w.S x*w.P x*f x)

abbrev Reg (f : Wave) := ContinuousOn f (Iio 0)
lemma Window.neg (w : Window z t) : uIcc w.a w.b ⊆ Iio 0 := negInterval w.ha w.hb
lemma Leg.cf (U : Leg) : Reg U.f := fun x hx => (U.free.d x hx).continuousAt.continuousWithinAt
lemma Leg.cv (U : Leg) : Reg U.v := fun x hx => (U.free.dd x hx).continuousAt.continuousWithinAt
lemma Window.cp (w : Window z t) : Reg w.P :=
  fun x hx => (w.phase x hx).continuousAt.continuousWithinAt
lemma Window.cs (w : Window z t) : Reg w.S :=
  fun x hx => (w.soft x hx).continuousAt.continuousWithinAt
lemma cvel {f : Wave} (hf : Reg f) : Reg (vel f) :=
  continuous_ofReal.continuousOn.neg.mul hf
lemma Window.int (w : Window z t) {f : Wave} (hf : Reg f) :
    IntervalIntegrable (rhs w.S f w.P) volume w.a w.b := by
  have ca : Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  exact (((((ca.pow 4).mul w.cp).mul w.cs).mul hf).mono w.neg).intervalIntegrable

lemma ibp {f v : Wave} (hv : Reg v) (hf : ∀ x : ℝ, x < 0 → HasDerivAt f (v x) x) :
    w.avg (vel v) - w.surf f = move z t (w.avg f) := by
  have cf : Reg f := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h : ∀ x ∈ uIcc w.a w.b,
      HasDerivAt (fun y : ℝ => (-1/(y:ℂ))^3*w.S y*w.P y*f y)
        (rhs w.S (vel v) w.P x + (3-z-t)*rhs w.S f w.P x) x := by
    intro x hx
    have hn := (mem_Iio.mp (w.neg hx))
    have he := ofReal_ne_zero.mpr hn.ne
    apply ((((((hasDerivAt_const x (-1 : ℂ)).div (dreal x) he).pow 3).mul (w.soft x hn)).mul
      (w.phase x hn)).mul (hf x hn)).congr_deriv
    simp only [rhs, vel, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring_nf
    simp only [inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero 2 he)]
    ring
  have i := w.int (cvel hv)
  have j := (w.int cf).const_mul (3-z-t)
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt h (i.add j)
  rw [intervalIntegral.integral_add i j, intervalIntegral.integral_const_mul] at a
  unfold Window.avg Window.surf Window.edge move
  rw [← a]
  ring

/-- The sum of pair contractions in a closed product f of free legs.
D²f+3Df = −2J, with D = −η ∂η. -/
structure Closed (f v J : Wave) : Prop where
  first : ∀ x : ℝ, x < 0 → HasDerivAt f (v x) x
  second : ∀ x : ℝ, x < 0 → HasDerivAt v ((2*x*v x-2*J x)/(x:ℂ)^2) x
  cont : Reg J

def cross (U V : Leg) (dot : ℂ) := contraction dot U.f V.f U.v V.v
def dp (U V : Leg) := dprod U.f V.f U.v V.v
lemma cdp (U V : Leg) : Reg (dp U V) := (U.cv.mul V.cf).add (U.cf.mul V.cv)
lemma ccross (U V : Leg) (dot : ℂ) : Reg (cross U V dot) :=
  (continuous_ofReal.continuousOn.pow 2).neg.mul
    ((U.cv.mul V.cv).add ((continuousOn_const.mul U.cf).mul V.cf))

lemma pair (U V : Leg) (hk : V.k^2 = U.k^2) :
    Closed (U.f*V.f) (dp U V) (cross U V (-U.k^2)) := by
  have h := product_eq U.free V.free (k := 0) (dot := -U.k^2) (by rw [hk]; ring)
  refine ⟨fun x hx => (h x hx).1, fun x hx => ?_, ccross _ _ _⟩
  simpa [dp,cross] using (h x hx).2

def triD (U V W : Leg) := dprod (U.f*V.f) W.f (dp U V) W.v
def triJ (U V W : Leg) (a b c : ℂ) :=
  cross U V a*W.f + cross V W b*U.f + cross W U c*V.f

lemma triple (U V W : Leg) (a b c : ℂ)
    (ha : W.k^2 = U.k^2+V.k^2+2*a) (hb : U.k^2 = V.k^2+W.k^2+2*b)
    (hc : V.k^2 = W.k^2+U.k^2+2*c) :
    Closed (U.f*V.f*W.f) (triD U V W) (triJ U V W a b c) := by
  refine ⟨fun x hx => ((U.free.d x hx).mul (V.free.d x hx)).mul (W.free.d x hx),
    fun x hx => ?_, (((ccross U V a).mul W.cf).add ((ccross V W b).mul U.cf)).add
      ((ccross W U c).mul V.cf)⟩
  have p := product_eq U.free V.free ha x hx
  apply ((p.2.mul (W.free.d x hx)).add (p.1.mul (W.free.dd x hx))).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne
  simp only [triD,triJ,dp,dprod,cross,contraction,potential,Pi.mul_apply,Pi.add_apply]
  field_simp
  ring_nf
  have e : b+c = -W.k^2 := by linear_combination -(hb+hc)/2
  rw [show b = -W.k^2-c by linear_combination e]
  ring

def current (z t q : ℂ) := -(move z t (move z t q)+3*move z t q)/2
lemma closed_avg {f v J : Wave} (h : Closed f v J) :
    w.avg J + (w.surf (vel v)+(z+t)*w.surf f)/2 = current z t (w.avg f) := by
  have hv : Reg v := fun x hx => (h.second x hx).continuousAt.continuousWithinAt
  let r : Wave := fun x => -3*vel v x-2*J x
  have cr : Reg r := (continuousOn_const.mul (cvel hv)).sub (continuousOn_const.mul h.cont)
  have dr : ∀ x : ℝ, x < 0 → HasDerivAt (vel v) (-(r x)/x) x := by
    intro x hx
    apply ((dreal x).neg.mul (h.second x hx)).congr_deriv
    have hn := ofReal_ne_zero.mpr hx.ne
    simp only [r,vel,Pi.neg_apply]
    field_simp
    ring
  have h2 := ibp w (cr.neg.div continuous_ofReal.continuousOn
    (fun x hx => ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)) dr
  have h1 := ibp w hv h.first
  have ev : w.avg (vel fun x => -r x / x) = -3*w.avg (vel v) - 2*w.avg J := by
    unfold Window.avg
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((w.int (cvel hv)).const_mul _) ((w.int h.cont).const_mul _)]
    apply intervalIntegral.integral_congr
    intro x hx
    have hn := ofReal_ne_zero.mpr (mem_Iio.mp (w.neg hx)).ne
    simp only [rhs, vel, r]
    field_simp
  erw [ev] at h2
  unfold current move
  unfold move at h1 h2
  linear_combination -h2/2 - (z+t)*h1/2
end Clock.Bulk
