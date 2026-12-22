module
public import MWZ.FreeModes
public import MWZ.FourierDensity
public import Clock.Oscillators

/-! Free-field variational problem. The canonical relation is imposed on
finite occupation vectors at one time. Neither a Wronskian nor a choice of
complex amplitude is initial data. -/
open Clock Clock.Bulk Clock.InIn Clock.Oscillator Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.FreeModes

def piMode (k M : ℝ) (f v : Wave) (t : ℝ) : ℂ :=
  deriv (fun e => Light.fourier k t M (f t) (conj (f t)) (v t) e) (conj (v t))

def force (k M : ℝ) (f v : Wave) (t : ℝ) : ℂ :=
  deriv (fun j => Light.fourier k t M (f t) j (v t) (conj (v t))) (conj (f t))

/-- Variation with respect to the opposite Fourier coordinate and
canonical quantization. The coefficient of the incident wave is free. -/
def Stationary (k M : ℝ) (f v : Wave) : Prop :=
  (∀ t : ℝ, t < 0 → HasDerivAt f (v t) t ∧
    HasDerivAt (piMode k M f v) (force k M f v t) t) ∧
  PositiveFrequency k f ∧
  ∀ ψ : State, FiniteParticle ψ → ∀ i j,
    phi (f (-1)) (dagger (piMode k M f v (-1)) ψ) i j -
    dagger (piMode k M f v (-1)) (phi (f (-1)) ψ) i j = I*ψ i j

variable {k M t : ℝ} {z : ℂ} {f v : Wave}

lemma pi_eq (ht : t < 0) : piMode k M f v t = v t/(t:ℂ)^2 :=
  Light.momentum _ _ _ _ _ _ _ ht

lemma force_eq (ht : t < 0) :
    force k M f v t = -((k:ℂ)^2 + M/(t:ℂ)^2)*f t/(t:ℂ)^2 := by
  simp only [force,Light.fourier_eq _ _ _ _ _ _ _ ht,Light.free]
  exact (((((hasDerivAt_id' (conj (f t))).const_mul ((k:ℂ)^2 + M/(t:ℂ)^2)).mul_const
    (f t)).const_sub (conj (v t)*v t)).div_const ((t:ℂ)^2)).deriv.trans (by ring)

theorem stationary_iff (hz : z*(3-z) = M) :
    Stationary k M f v ↔ Normal k z f v := by
  have eq : piMode k M f v (-1) = v (-1) := by simp [pi_eq (by norm_num : (-1:ℝ)<0)]
  simp only [Stationary,eq,← ccr_finite,ccr_iff,Normal,CanonicalAt]
  refine and_congr_left fun _ => ?_
  constructor
  · intro e
    refine ⟨fun x hx => (e x hx).1,?_⟩
    intro x hx
    have a := ((e x hx).2.mul ((dreal x).pow 2))
    have b : (fun y => piMode k M f v y * (y:ℂ)^2) =ᶠ[𝓝 x] v := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have h := mem_Iio.mp hy
      rw [pi_eq h,div_mul_cancel₀ _ (pow_ne_zero 2 (ofReal_ne_zero.mpr h.ne))]
    apply (a.congr_of_eventuallyEq b.symm).congr_deriv
    simp only [Pi.pow_apply,force_eq hx,pi_eq hx,potential,hz]
    field_simp [ofReal_ne_zero.mpr hx.ne]
    ring
  · intro h x hx
    have b : piMode k M f v =ᶠ[𝓝 x] (fun y => v y/(y:ℂ)^2) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using pi_eq hy
    refine ⟨h.d x hx,?_⟩
    have ne := ofReal_ne_zero.mpr hx.ne
    apply (((h.dd x hx).div ((dreal x).pow 2) (pow_ne_zero 2 ne)).congr_of_eventuallyEq b).congr_deriv
    simp only [Pi.pow_apply,force_eq hx,potential,hz]
    field_simp
    ring

def Predictions (k M : ℝ) (u w : Wave) : Prop :=
  Stationary k M u w ∧
  ∀ f v : Wave, Stationary k M f v →
    (∃ ζ : ℂ, ζ * conj ζ = 1 ∧ ∀ t : ℝ, t < 0 → f t = ζ*u t ∧ v t = ζ*w t) ∧
    (∀ C : ℂ, Tendsto (fun x : ℝ => f x/x * exp (ix k*x)) atBot (𝓝 C) →
      C ≠ 0 ∧ C * conj C = 1/(2*(k:ℂ))) ∧
    (∀ t : ℝ, t < 0 → f t*conj (v t) - v t*conj (f t) = I*(t:ℂ)^2) ∧
    ∀ x y : ℝ, x < 0 → y < 0 →
      expect (phi (f x)) (dagger (f y)) = u x * conj (u y) ∧
      expect (phi (f x)) (phi (f y)) = 0 ∧
      expect (phi (v x)) (dagger (f y)) = w x * conj (u y) ∧
      expect (phi (f x)) (dagger (v y)) = u x * conj (w y) ∧
      expect (phi (v x)) (dagger (v y)) = w x * conj (w y)

theorem predict (hz : z*(3-z) = M) (h : Normal k z f v) : Predictions k M f v := by
  have hr : conj (z*(3-z)) = z*(3-z) := by rw [hz,conj_ofReal]
  refine ⟨(stationary_iff hz).mpr h,?_⟩
  intro u w e
  obtain ⟨a,b,d⟩ := (stationary_iff hz).mp e
  refine ⟨canonical_unique hr a h.1 b h.2.1 d h.2.2,
    fun _ g => (canonical_amplitude hr a g d).2,fun _ ht => canonical_transport hr a d ht,?_⟩
  intro x y hx hy
  obtain ⟨i,j,p,q⟩ := canonical_two_point hr a h.1 b h.2.1 d h.2.2 hx hy
  exact ⟨(two_point _ _).1.trans i,(two_point _ _).2.2.1,(two_point _ _).1.trans j,
    (two_point _ _).1.trans p,(two_point _ _).1.trans q⟩

theorem quantization (k M : ℝ) (hk : 0 < k) (hM : 9/4 < M) :
    let m := Real.sqrt (M-9/4)
    Predictions k 0 (Light.u k) (Light.du k) ∧
    Predictions k M (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m) := by
  intro m
  have e : m^2 + 9/4 = M := by rw [show m^2 = M-9/4 from Real.sq_sqrt (by linarith),sub_add_cancel]
  have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
  exact ⟨predict (by simp) (light_normal hk),
    predict (by rw [mass];simpa using congrArg Complex.ofReal e) (heavy_normal hk hm)⟩

end MWZ.FreeModes
