module
public import MWZ.LineTotal
/-! Read one signed coefficient by dilating the soft momentum.
The carrier is removed first. No lower bound on λ−μ is needed. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Spectrum

def dilation (v : ℝ) := Real.exp (Real.pi/(2*v))
def sample (v : ℝ) (F : Wave) (k : ℝ) :=
  (F (dilation v*k) - tone (-v) (dilation v) * F k) /
    (tone v (dilation v) - tone (-v) (dilation v)) / tone v k
def read (v : ℝ) (F : Wave) := limUnder pos0 (sample v F)

lemma apart {v : ℝ} (h : v ≠ 0) :
    tone v (dilation v) ≠ tone (-v) (dilation v) := by
  have a : 0 < dilation v := Real.exp_pos _
  have t : tone (v - -v) (dilation v) = -1 := by
    rw [tone,cpow_def_of_ne_zero (ofReal_ne_zero.mpr a.ne'),← ofReal_log a.le,
      ix,← mul_assoc,← ofReal_mul,dilation,Real.log_exp,
      show Real.pi/(2*v)*(v - -v) = Real.pi by field_simp;ring,exp_pi_mul_I]
  rw [tone,show ix (v - -v) = ix v - ix (-v) by simp [ix,add_mul],
    cpow_sub _ _ (ofReal_ne_zero.mpr a.ne')] at t
  intro e
  unfold tone at e
  rw [e,div_self (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr a.ne')))] at t
  norm_num at t

theorem identify {v : ℝ} (hv : v ≠ 0) {F : Wave} {A B : ℂ}
    (h : Tendsto (fun k => F k - (tone v k*A + tone (-v) k*B)) pos0 (𝓝 0)) :
    Tendsto (sample v F) pos0 (𝓝 A) := by
  have a : 0 < dilation v := Real.exp_pos _
  have d := ((h.comp (shrink a)).sub (h.const_mul (tone (-v) (dilation v)))).div_const
    (tone v (dilation v) - tone (-v) (dilation v))
  rw [mul_zero,sub_zero,zero_div] at d
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := d.norm
  rw [norm_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have j : tone v k ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (mem_Ioi.mp hk).ne'))
  have y := sub_ne_zero.mpr (apart hv)
  have t : ‖tone v k‖ = 1 := External.amp_unit _ hk
  simp only [Function.comp_apply,step a (mem_Ioi.mp hk),sample]
  rw [div_sub' j,norm_div _ (tone v k),t,div_one]
  congr 1
  field_simp
  ring
end MWZ.Triad
