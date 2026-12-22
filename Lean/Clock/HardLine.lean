module
public import PhyslibAlpha.Mathematics.Analysis.Green
public import Clock.Bulk
/-! Ordered Green functions. The derivative insertion is compared to a
phase times a free leg by solving its boundary-value problem. -/
open Complex Set MeasureTheory
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

structure Kernel (k z : ℂ) where
  u : Wave
  v : Wave
  du : Wave
  dv : Wave
  hu : Free k z u du
  hv : Free k z v dv
  wr : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = (x:ℂ)^2
  A : ℂ
  B : ℂ

variable {k z t : ℂ} (w : Window z t)

structure Sol (k z : ℂ) (F : Wave) where
  f : Wave
  v : Wave
  first : ∀ x : ℝ, x < 0 → HasDerivAt f (v x) x
  second : ∀ x : ℝ, x < 0 → HasDerivAt v
    ((F x+2*x*v x-potential k z x*f x)/(x:ℂ)^2) x
  cf : Reg F

def Window.solve (w : Window z t) (L : Kernel k z) (F : Wave) (hf : Reg F) : Sol k z F :=
  let p := left w.a L.A L.v F
  let q := right w.b L.B L.u F
  let h := convolution w.ha w.hb L.hu L.hv L.wr hf L.A L.B
  ⟨combine L.u L.v p q, combine L.du L.dv p q, fun x hx => (h x hx).1,
    fun x hx => (h x hx).2, hf⟩

variable {F : Wave}
lemma Sol.cont (G : Sol k z F) : Reg G.f :=
  fun x hx => (G.first x hx).continuousAt.continuousWithinAt

def Window.mass (w : Window z t) (f : Wave) :=
  ∫ x in w.a..w.b, (-1/(x:ℂ))^4*w.S x*f x

lemma mass_add {f g : Wave} (hf : Reg f) (hg : Reg g) :
    w.mass (f+g) = w.mass f + w.mass g := by
  have ca : Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have h := ((ca.pow 4).mul w.cs)
  simp only [Window.mass, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add ((h.mul hf).mono w.neg).intervalIntegrable
    ((h.mul hg).mono w.neg).intervalIntegrable

lemma mass_scale (b : ℂ) (f : Wave) : w.mass (b • f) = b*w.mass f := by
  unfold Window.mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma mass_phase (f : Wave) : w.mass (w.P*f) = w.avg f := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Pi.mul_apply,rhs]
  ring

/-- Two time integrals with the outer Green flux removed. -/
def cut (U : Leg) (G : Sol U.k z F) :=
  (∫ x in w.a..w.b, lhs w.S U.v G.f x) +
    w.edge (flux z w.S U.f U.v G.f G.v)/(2*z)

lemma cut_eq (U : Leg) (G : Sol U.k z F) (hz : z ≠ 0) :
    cut w U G = pinch z (w.mass (U.f*F)) := by
  have h : Modes w.a w.b z U.k w.S U.f U.v G.f G.v F :=
    ⟨fun _ hx => ofReal_ne_zero.mpr (mem_Iio.mp (w.neg hx)).ne,
     fun x hx => w.soft x (w.neg hx), fun x hx => U.free.d x (w.neg hx),
     fun x hx => G.first x (w.neg hx), fun x hx => by
       simpa [potential] using U.free.dd x (w.neg hx),
     fun x hx => G.second x (w.neg hx), G.cf.mono w.neg⟩
  have e := green h
  have a : w.mass (U.f*F) = ∫ x in w.a..w.b, rhs w.S U.f F x := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Pi.mul_apply,rhs]
    ring
  rw [a]
  unfold cut Window.edge pinch
  field_simp
  linear_combination -e

def joint (U V : Leg) (dot : ℂ) (G : Sol k z F) :=
  (∫ x in w.a..w.b, rhs w.S (cross U V dot) G.f x) +
    w.edge (flux z w.S (U.f*V.f) (dp U V) G.f G.v)/2

lemma joint_eq (U V : Leg) (dot : ℂ) (G : Sol k z F)
    (hk : k^2 = U.k^2+V.k^2+2*dot) :
    joint w U V dot G = split z (w.mass (U.f*V.f*F)) (w.mass (vel (dp U V)*G.f)) := by
  have e := mixed_reduction w.ha w.hb U.free V.free hk
    (fun x hx => w.soft x (w.neg hx)) (fun x hx => G.first x (w.neg hx))
    (fun x hx => G.second x (w.neg hx)) (G.cf.mono w.neg)
  have a : w.mass (U.f*V.f*F) = ∫ x in w.a..w.b, rhs w.S (U.f*V.f) F x := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Pi.mul_apply,rhs]
    ring
  have b : w.mass (vel (dp U V)*G.f) = ∫ x in w.a..w.b, lhs w.S (dp U V) G.f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hn := ofReal_ne_zero.mpr (mem_Iio.mp (w.neg hx)).ne
    simp only [Pi.mul_apply,lhs,vel]
    field_simp
  rw [a,b]
  unfold joint cross dp Window.edge split
  dsimp only at e
  rw [e]
  ring

def charge (w : Window z t) (U : Leg) := (-I) • (w.P*U.f)
def neutral (w : Window z t) (U : Leg) (d l h : ℂ) :=
  (-2*d*l*h) • (w.P*vel U.v)
def full (w : Window z t) (U : Leg) (d l h : ℂ) :=
  charge w U + neutral w U d l h
lemma ccharge (U : Leg) : Reg (charge w U) := (w.cp.mul U.cf).const_smul _
lemma cneutral (U : Leg) (d l h : ℂ) : Reg (neutral w U d l h) :=
  (w.cp.mul (cvel U.cv)).const_smul _
lemma cfull (U : Leg) (d l h : ℂ) : Reg (full w U d l h) :=
  (ccharge w U).add (cneutral w U d l h)

def rate (w : Window z t) (U : Leg) : Wave :=
  fun x => (t*w.P x/x)*U.f x+w.P x*U.v x

lemma phase_source (U : Leg) (x : ℝ) (hx : x < 0) :
    HasDerivAt (w.P*U.f) (rate w U x) x ∧ HasDerivAt (rate w U)
      ((((z-t)*(3-z-t))*(w.P*U.f) x-2*t*(w.P*vel U.v) x+
        2*x*rate w U x-potential U.k z x*(w.P*U.f) x)/(x:ℂ)^2) x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  have hp := w.phase x hx
  have hf := U.free.d x hx
  refine ⟨hp.mul hf,?_⟩
  apply ((((hp.const_mul t).div (dreal x) hn).mul hf).add (hp.mul (U.free.dd x hx))).congr_deriv
  simp only [Pi.mul_apply,Pi.div_apply,rate,potential,vel]
  field_simp
  ring

/-- The hard mixing with boundary data induced from the nonderivative
solution. This formula is verified against the full source below. -/
def shifted (U : Leg) (G : Sol U.k z (charge w U)) (d h : ℂ) :=
  (1-d) • G.f + (-I*d*h) • (w.P*U.f)

def shiftSol (U : Leg) (G : Sol U.k z (charge w U)) (d l h : ℂ)
    (ht : t = l*I) (hh : h*(3-z-t)*(z-t) = 1) : Sol U.k z (full w U d l h) where
  f := shifted w U G d h
  v := (1-d) • G.v + (-I*d*h) • rate w U
  first x hx := ((G.first x hx).const_mul _).add (((phase_source w U x hx).1).const_mul _)
  second x hx := by
    apply (((G.second x hx).const_mul (1-d)).add
      (((phase_source w U x hx).2).const_mul (-I*d*h))).congr_deriv
    simp only [shifted,full,neutral,charge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have e : I*t = -l := by rw [ht,mul_left_comm,← sq,I_sq];ring
    have hn := ofReal_ne_zero.mpr hx.ne
    field_simp
    linear_combination -I*d*(w.P*U.f) x * hh + 2*d*h*(w.P*vel U.v) x * e
  cf := cfull w U d l h

def bracket (G : Sol k z F) (v dv : Wave) (x : ℝ) :=
  (G.v x*v x-G.f x*dv x)/(x:ℂ)^2

lemma bracket_diff (G : Sol k z F) {v dv : Wave} (hv : Free k z v dv)
    (a b : ℝ) (ha : a < 0) (hb : b < 0) :
    (∫ x in a..b, density v F x) = bracket G v dv b - bracket G v dv a := by
  have h := negInterval ha hb
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((density_cont hv G.cf).mono h).intervalIntegrable
  intro x hx
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp (h hx)).ne
  apply ((((G.second x (h hx)).mul (hv.d x (h hx))).sub
    ((G.first x (h hx)).mul (hv.dd x (h hx)))).div ((dreal x).pow 2)
      (pow_ne_zero 2 hn)).congr_deriv
  simp only [density,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
  field_simp
  ring

namespace GreenData

def P (x : ℝ) := 2 * (x:ℂ) / (x:ℂ)^2
def Q (k z : ℂ) (x : ℝ) := -potential k z x / (x:ℂ)^2

lemma free {u du : Wave} (hu : Clock.InIn.Free k z u du) :
    VariationOfParameters.Free (Iio 0) P (Q k z) u du := by
  refine ⟨hu.d, fun x hx => (hu.dd x hx).congr_deriv ?_⟩
  unfold P Q
  ring

end GreenData

/-- Reconstruct the shifted line from the *ordered* integral of the full
source. The error for arbitrary contour data is exactly two endpoint modes. -/
theorem reconstruct (L : Kernel k z) (G : Sol k z F) (x : ℝ) (hx : x < 0) :
    (w.solve L F G.cf).f x = G.f x +
      L.u x*(L.A-bracket G L.v L.dv w.a) + L.v x*(L.B+bracket G L.u L.du w.b) := by
  open VariationOfParameters GreenData in
  exact (by
    let W := signedWronskian L.u L.du L.v L.dv
    let f := fun y : ℝ => F y / (y:ℂ)^2
    have hn (y : ℝ) (hy : y ∈ Iio (0:ℝ)) : (y:ℂ)^2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mem_Iio.mp hy).ne)
    have hw (y : ℝ) (hy : y ∈ Iio (0:ℝ)) : W y ≠ 0 := by
      rw [show W y = (y:ℂ)^2 from L.wr y hy]
      exact hn y hy
    have hg : Driven (Iio 0) P (Q k z) f G.f G.v := by
      refine ⟨G.first, fun y hy => (G.second y hy).congr_deriv ?_⟩
      unfold f P Q
      ring
    have h := (VariationOfParameters.reconstruct ordConnected_Iio w.ha w.hb (free L.hu) (free L.hv)
      hw (G.cf.div (Complex.continuous_ofReal.pow 2).continuousOn hn) hg L.A L.B x hx).1
    have e (v : Wave) (y : ℝ) (hy : y < 0) : v y * (f y / W y) = InIn.density v F y := by
      rw [show W y = (y:ℂ)^2 from L.wr y hy]
      unfold f InIn.density
      ring
    have el := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := w.a) (b := x)
      (fun y hy => e L.v y (InIn.negInterval w.ha hx hy))
    have er := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := x) (b := w.b)
      (fun y hy => e L.u y (InIn.negInterval hx w.hb hy))
    simp only [VariationOfParameters.combine, VariationOfParameters.left, VariationOfParameters.right, signedWronskian, Pi.div_apply, Pi.pow_apply] at h
    unfold f W signedWronskian at el er
    rw [el, er, L.wr w.a w.ha, L.wr w.b w.hb] at h
    simpa only [Window.solve, InIn.combine, InIn.left, InIn.right, bracket, mul_comm] using h)

end Clock.Bulk
