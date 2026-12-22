module
public import MWZ.LocalResult
public import Clock.SoftRetarded
import all PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Remainder
/-! Evaluate the future Wronskian of the soft power with a full hard
BD mode. Both Euler powers are included, including their derivatives. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
variable {k m v x : ℝ}

def core (v : ℝ) (U D : Wave) (x : ℝ) :=
  Bulk.power (Δ v) x / (x:ℂ)^3 * (Δ v * U x - x * D x)
def coef (k v : ℝ) := -2 * ix v * BD.late (-v) * (k:ℂ)^ix (-v)
def rest (v x : ℝ) :=
  BD.Schlafli.edge x * speed v (BD.Schlafli.edge x) -
    ix v * continuation v (BD.Schlafli.edge x) +
    ix v * ((BD.Schlafli.edge x)^(-ix v)*Gamma (ix v))

private lemma vanishes (hv : v ≠ 0) : Tendsto (rest v) (𝓝[>] 0) (𝓝 0) :=
  Cosmology.Inflation.Massive.Schlafli.error_zero v hv

lemma mode_eq (hk : 0 < k) (hx : x < 0) :
    core v (mode k v) (dmode k v) x =
    coef k v + ((↑(-x:ℝ):ℂ)^ix v) * (factor * rest v (-k*x)) := by
  have n := ofReal_ne_zero.mpr hx.ne
  have z := ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'
  have hxk : 0 < -k*x := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx
  have e := BD.Schlafli.branch (-v) (-k*x) hxk
  rw [neg_neg] at e
  have q : (↑(-x:ℝ):ℂ)^ix v * (↑(-k*x:ℝ):ℂ)^ix (-v) = (k:ℂ)^ix (-v) := by
    rw [show -k*x = k*(-x) by ring,ofReal_mul,mul_cpow_ofReal_nonneg hk.le (neg_pos.mpr hx).le,
      mul_left_comm,← cpow_add _ _ z]
    simp [ix]
  have pow : Bulk.power (Δ v) x * Bulk.power (3/2) x = -(x:ℂ)^3 * (↑(-x:ℝ):ℂ)^ix v := by
    rw [Bulk.power,Bulk.power,← cpow_add _ _ z,show Δ v +3/2=((3:ℕ):ℂ)+ix v by unfold Δ;push_cast;ring,
      cpow_add _ _ z,cpow_natCast]
    push_cast
    ring
  have h : (x:ℂ) * (beta*(-k)) = BD.Schlafli.edge (-k*x) := by
    simp only [beta,BD.Schlafli.edge,ofReal_mul,ofReal_neg]
    ring
  have b : (x:ℂ)* dmode k v x - Δ v * mode k v x =
      Bulk.power (3/2) x * (factor * rest v (-k*x) -
        2*ix v*BD.late (-v)*(↑(-k*x:ℝ):ℂ)^ix (-v)) := by
    unfold mode dmode outgoing rest Δ
    rw [mul_assoc (2 * ix v),← e]
    field_simp
    simp only [neg_mul] at h
    rw [← h]
    ring
  rw [core,← neg_sub, b,div_mul_eq_mul_div, mul_neg,← mul_assoc,pow]
  unfold coef
  nth_rw 1 [← q]
  field_simp
  ring

lemma of_sign (h : v^2=m^2) : mode k m = mode k v ∧ dmode k m = dmode k v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · exact ⟨rfl,rfl⟩
  have e : continuation (-m) = continuation m := by
    ext z : 1
    simp only [continuation,neg_neg]
    ring
  have f : speed (-m) = speed m := by
    ext z : 1
    simp only [speed,neg_neg,add_comm]
  constructor <;> funext t <;> simp only [mode,dmode,outgoing,e,f]

theorem mode_limit (hk : 0 < k) (hm : m ≠ 0) (h : v^2=m^2) :
    Tendsto (core v (mode k m) (dmode k m)) future (𝓝 (coef k v)) := by
  have hv : v ≠ 0 := fun e => (pow_ne_zero 2 hm) (by rw [← h,e];norm_num)
  have b : Tendsto (fun t : ℝ => -k*t) future (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))).const_mul (-k)
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  have a := ((vanishes hv).comp b).const_mul factor
  rw [mul_zero] at a
  rw [(of_sign (k := k) h).1,(of_sign (k := k) h).2,← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp a).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mode_eq hk (mem_Iio.mp ht),add_sub_cancel_left,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
  simp [ix]
end MWZ.Flux
