module
public import MWZ.OrigSeam

/-! Original direct, derivative mixing and cubic vertices at leading
soft kinematics. The hard mixed line has not been replaced by an
algebraic coefficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

lemma opposite (p : MWZ.Window.Vec) :
    (MWZ.Window.scalar p (-p):ℂ) = -(MWZ.Window.mag p : ℂ)^2 := by
  rw [← ofReal_pow,MWZ.Window.mag_square]
  simp [MWZ.Window.scalar]

theorem from_action (P : MWZ.Window.Model) (dag : Bool) (p : MWZ.Window.Vec)
    (U : Leg) (hk : U.k = MWZ.Window.mag p) {H : Mode} (h : CorrectDot H) (j : Reg H.dot)
    {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (∫ x in a..b, measureVertex (mixAt P dag p (-p) (lightMode U) H) x) =
      (if dag then P.BG/(P.Λ:ℂ) else -conj P.BG/(P.Λ:ℂ)) *
        ((∫ x in a..b, measureVertex (residual
          (if dag then P.c else -(P.c:ℂ)) P.l U H) x) -
          I * (surface U H b - surface U H a)) := by
  rw [mix_eq,opposite,← hk,← mixing_ibp U ha hb h j,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [measureVertex,mul_div_assoc]

theorem late_surface (r : ℝ) (s : ℂ) (hs : s^2 = 1) {H : Mode} (h : Falls 3 H.val) :
    Tendsto (surface (external r s hs) H) future (𝓝 0) := by
  apply future_zero _ _ h
  apply Falls.quadratic (cvel (external r s hs).cv)
  apply (light_jet r s (extNorm r) hs).slope.neg_left.congr' _ (EventuallyEq.rfl)
  filter_upwards with x
  change -(x * (external r s hs).v x) = -(x:ℂ) * (external r s hs).v x
  rw [neg_mul]

variable {k z : ℂ} {F : Wave} (U : Leg)
def softLeg (z t : ℂ) : Mode :=
  ⟨power z * power t,fun x => -(z+t)*(power z x*power t x)⟩
def combined (z : ℂ) (f v : Wave) : Mode :=
  ⟨power z * f,fun x => power z x*(-z*f x - (x:ℂ)*v x)⟩

lemma product_dot (G : Sol k z F) : CorrectDot (combined z G.f G.v) := by
  intro x hx
  apply ((power_deriv z x hx).mul (G.first x hx)).congr_deriv
  have n := ofReal_ne_zero.mpr hx.ne
  simp only [combined]
  field_simp
  ring

lemma product_reg (G : Sol k z F) : Reg (combined z G.f G.v).dot := by
  have v : Reg G.v := fun x hx => (G.second x hx).continuousAt.continuousWithinAt
  have p : Reg (power z) := fun x hx => (power_deriv z x hx).continuousAt.continuousWithinAt
  exact p.mul ((continuousOn_const.mul G.cont).sub (continuous_ofReal.continuousOn.mul v))

lemma direct_density (t : ℂ) {x : ℝ} (hx : x < 0) :
    measureVertex (direct (-U.k^2) (lightMode U) (lightMode U) (softLeg z t)) x =
      rhs (power z) (cross U U (-U.k^2)) (power t) x := by
  have n := ofReal_ne_zero.mpr hx.ne
  simp only [measureVertex,direct,grad,lightMode,vel,softLeg,Pi.mul_apply,
    rhs,Bulk.cross,Clock.InIn.contraction]
  field_simp
  ring

def vertex (z : ℂ) (c l : ℝ) (f v : Wave) :=
  measureVertex (Original.current c l (-U.k^2) 0 (lightMode U)
    (softLeg z (ix l)) (rotateLeg (-l) f v))

set_option maxHeartbeats 1000000 in
theorem vertex_eq (c l : ℝ) (f v : Wave) {x : ℝ} (hx : x < 0) :
    vertex U z c l f v x = -I * density U (combined z f v) x +
      (2*I*(z+ix l)+2*c*l)*lhs (power z) U.v f x := by
  have n := ofReal_ne_zero.mpr hx.ne
  have e : ix (-l) = -ix l := by simp [ix]
  have q := phases (ix l) hx
  simp only [vertex,measureVertex,Original.current,density,grad,lightMode,vel,softLeg,
    combined,rotateLeg,Clock.Bulk.logDeriv,Pi.mul_apply,e,lhs]
  field_simp
  grind only

theorem current_ibp (c l : ℝ) (G : Sol k z F) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (∫ x in a..b, vertex U z c l G.f G.v x) =
      -I * (surface U (combined z G.f G.v) b - surface U (combined z G.f G.v) a) +
      (2*I*(z+ix l)+2*c*l)*(∫ x in a..b, lhs (power z) U.v G.f x) := by
  have h := product_dot G
  have j := product_reg G
  have p : Reg (power z) := fun x hx => (power_deriv z x hx).continuousAt.continuousWithinAt
  have ca : Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have f : Reg (fun x => -I*density U (combined z G.f G.v) x) :=
    continuousOn_const.mul (continuous_density U h j)
  have g : Reg (fun x => (2*I*(z+ix l)+2*c*l)*lhs (power z) U.v G.f x) :=
    continuousOn_const.mul ((((ca.pow 3).mul p).mul U.cv).mul G.cont)
  have s := InIn.negInterval ha hb
  rw [← ibp U ha hb h j,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (f.mono s).intervalIntegrable (g.mono s).intervalIntegrable]
  exact intervalIntegral.integral_congr fun _ hx => vertex_eq U c l G.f G.v (s hx)

end MWZ.Original.Bridge
