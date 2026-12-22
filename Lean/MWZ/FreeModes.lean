module
public import MWZ.FiniteContour
public import Clock.Canonical
public import Clock.Waveforms

/-! Existence of canonically normalized positive-frequency solutions.
The explicit modes serve as witnesses; uniqueness of the contractions
is established separately for arbitrary mode functions. -/
open Complex Clock Clock.Bulk Clock.InIn Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.FreeModes

def Normal (k : ℝ) (z : ℂ) (f v : Wave) : Prop :=
  Free k z f v ∧ PositiveFrequency k f ∧ CanonicalAt f v

lemma light_normal {k : ℝ} (hk : 0 < k) : Normal k 0 (Light.u k) (Light.du k) := by
  refine ⟨⟨fun t _ => Light.first k t,?_⟩,?_,?_⟩
  · intro t ht
    apply (Light.eom k t ht.ne).congr_deriv
    simp only [potential,zero_mul,add_zero]
    field_simp [ofReal_ne_zero.mpr ht.ne]
  · refine ⟨ix k / Real.sqrt (2*k^3),?_⟩
    have inv : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atBot (𝓝 0) := by
      simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal
    have h := (inv.add_const (ix k)).div_const (Real.sqrt (2*k^3):ℂ)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have e : exp (-ix k*x)*exp (ix k*x) = 1 := by rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
    rw [Light.u, div_right_comm,div_mul_eq_mul_div,div_mul_eq_mul_div,
      mul_assoc, e,mul_one,add_div (1:ℂ),one_div,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hx.ne)]
  · simpa [CanonicalAt] using Light.wronskian k (-1) hk

lemma mass (m : ℝ) : Δ m*(3-Δ m) = ((m:ℂ)^2+9/4) := by
  unfold Δ
  linear_combination -phase_sq m

lemma real_mass (m : ℝ) : conj (Δ m*(3-Δ m)) = Δ m*(3-Δ m) := by
  rw [mass];simp [map_ofNat]

open BD.Schlafli in
lemma heavy_normal {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    Normal k (Δ m) (BD.Schlafli.mode k m) (dmode k m) := by
  let H := vacuum hk hm.ne'
  refine ⟨H.free,⟨_,H.field⟩,?_⟩
  change H.u (-1)*conj (H.du (-1)) - H.du (-1)*conj (H.u (-1)) = I
  have e := H.wronskian (-1) (by norm_num)
  simp only [Vacuum.v,Vacuum.dv,ofReal_neg,ofReal_one,neg_sq,one_pow] at e
  apply mul_left_cancel₀ I_ne_zero
  linear_combination -e - I_sq

/-- At late time the field is evaluated as a one-sided limit. Only
the other end may carry the time derivative. -/
theorem light_boundary {k : ℝ} (hk : 0 < k) {f v : Wave} (h : Normal k 0 f v)
    {t : ℝ} (ht : t < 0) :
    Tendsto (fun x => f x * conj (f t)) (𝓝[<] 0) (𝓝 ((Dyson.leg k true).f t)) ∧
    Tendsto (fun x => f x * conj (v t)) (𝓝[<] 0) (𝓝 ((Dyson.leg k true).v t)) := by
  have j := light_normal hk
  have e {x : ℝ} (hx : x < 0) := canonical_two_point (by simp : conj ((0:ℂ)*(3-0)) = 0*(3-0))
    h.1 j.1 h.2.1 j.2.1 h.2.2 j.2.2 hx ht
  have h₀ := (Light.first k 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 0))
  have a : Light.u k 0 * conj (Light.u k t) = (Dyson.leg k true).f t :=
    Dyson.external_eq (fun _ => k) (i := 0) hk true t
  have b : Light.u k 0 * conj (Light.du k t) = (Dyson.leg k true).v t :=
    Dyson.slope_eq (fun _ => k) (i := 0) hk true ht
  rw [← a,← b]
  constructor
  · apply (h₀.mul_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (e hx).1.symm
  · apply (h₀.mul_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (e hx).2.2.1.symm

end MWZ.FreeModes
