module
public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Remainder
public import Clock.BDModeVacuum
/-! Uniqueness of the positive-frequency solution on the physical
half-line. In particular (3.9) follows from the free equation and the
past field limit alone. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Vacuum
open InIn

variable {k m : ℝ} (h j : Vacuum k m)

private lemma cross {u du : Wave} (hf : Free k (Δ m) u du) {s : ℝ}
    (hd : BDData k s u du) (x : ℝ) (hx : x < 0) :
    (h.du x-j.du x)*u x - du x*(h.u x-j.u x) = 0 := by
  let b (y : ℝ) := ((h.du y-j.du y)*u y - du y*(h.u y-j.u y))/(y:ℂ)^2
  have d (y : ℝ) (hy : y < 0) : HasDerivAt b 0 y := by
    have n := ofReal_ne_zero.mpr hy.ne
    apply (((((h.free.dd y hy).sub (j.free.dd y hy)).mul (hf.d y hy)).sub
      ((hf.dd y hy).mul ((h.free.d y hy).sub (j.free.d y hy)))).div
        ((dreal y).pow 2) (pow_ne_zero _ n)).congr_deriv
    simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    field_simp
    ring
  have same (y : ℝ) (hy : y < 0) : b y = b x := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := b) (f' := fun _ => 0) (a := y) (b := x)
      (fun _ hu => d _ (negInterval hy hx hu)) intervalIntegrable_const
    exact (sub_eq_zero.mp (by simpa using e.symm)).symm
  obtain ⟨c,cu,cv⟩ := hd
  have e := ((((h.velocity.sub j.velocity).mul cu).sub
    (cv.mul (h.field.sub j.field)))).norm
  simp only [sub_self,zero_mul,mul_zero,norm_zero] at e
  have t : Tendsto (fun _ : ℝ => ‖b x‖) atBot (𝓝 0) := by
    apply e.congr'
    filter_upwards [eventually_lt_atBot 0] with y hy
    rw [← same y hy,← show b y * exp (ix k*y) * exp (-freq k s*y) =
      (h.du y/y*exp (ix k*y)-j.du y/y*exp (ix k*y))*(u y/y*exp (-freq k s*y)) -
      du y/y*exp (-freq k s*y)*(h.u y/y*exp (ix k*y)-j.u y/y*exp (ix k*y)) by
        unfold b; ring]
    simp [ix,freq,norm_exp]
  have eq : b x = 0 := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)
  simpa using (div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))).mp eq

theorem unique : EqOn h.u j.u (Iio 0) ∧ EqOn h.du j.du (Iio 0) := by
  have r (x : ℝ) (hx : x < 0) : h.u x = j.u x ∧ h.du x = j.du x := by
    have a := cross h j h.free h.posData x hx
    have b := cross h j h.negative h.negData x hx
    have c := h.wronskian x hx
    have n := pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne)
    constructor
    · apply mul_right_cancel₀ n
      linear_combination h.u x*b - h.v x*a - (h.u x-j.u x)*c
    · apply mul_right_cancel₀ n
      linear_combination h.du x*b - h.dv x*a - (h.du x-j.du x)*c
  exact ⟨fun x hx => (r x hx).1,fun x hx => (r x hx).2⟩
end Clock.Bulk.Vacuum

namespace Clock.BD.Schlafli
open Bulk
variable {k m : ℝ} {u du : Wave}

/-- The unique free mode fixed by the past field limit is the real-time
Schläfli boundary. No derivative datum or late branch is prescribed. -/
theorem mode_eq (hk : 0 < k) (hm : m ≠ 0) (hf : InIn.Free k (Δ m) u du)
    (hp : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 (incomingNorm k))) :
    EqOn u (mode k m) (Iio 0) ∧ EqOn du (dmode k m) (Iio 0) :=
  Vacuum.unique ⟨u,du,hk,hf,hp,velocity_of_field hf hp⟩ (vacuum hk hm)

/-- (3.9), including the two complex coefficients, from the free equation
and the normalized positive-frequency condition. -/
theorem late_of_free (hk : 0 < k) (hm : m ≠ 0) (hf : InIn.Free k (Δ m) u du)
    (hp : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 (incomingNorm k))) :
    Tendsto (fun t : ℝ => u t / power (3/2) t -
      (late m*(↑(-k*t:ℝ):ℂ)^ix m + late (-m)*(↑(-k*t:ℝ):ℂ)^ix (-m))) (𝓝[<] 0) (𝓝 0) := by
  have e : Tendsto (fun t : ℝ => -k*t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))).const_mul (-k)
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  have lim : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).pow 2
  have h := Cosmology.Inflation.Massive.Schlafli.quadratic_error hm
  apply ((h.trans_tendsto lim).comp e).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : power (3/2) t ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))
  rw [(mode_eq hk hm hf hp).1 ht, mode, mul_div_cancel_left₀ _ hn]
  rfl

end Clock.BD.Schlafli
