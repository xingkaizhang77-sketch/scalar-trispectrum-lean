module
public import MWZ.ReturnJointEnd
/-! Uniform control at moving argument k t on the entire negative half-axis. No restriction on k t. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


def small := Ioc (0:ℝ) 1
lemma eventually_small : ∀ᶠ k in pos0, k ∈ small := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with k hk hl using ⟨hk,(mem_Iio.mp hl).le⟩

structure Family (F : ℝ → Wave) : Prop where
  reg : ∀ k ∈ small, Bulk.Reg (F k)
  dom : ∃ g : ℝ → ℝ, ExpTail g ∧ ContinuousOn g (Ioi 0) ∧
    ∀ k ∈ small, ∀ t : ℝ, t<0 → ‖F k t‖ ≤ g (-t)

variable {F G : ℝ → Wave}
lemma Family.const (z : ℂ) : Family (fun _ _ => z) :=
  ⟨fun _ _ => continuousOn_const,_,ExpTail.const ‖z‖,continuousOn_const,fun _ _ _ _ => le_rfl⟩

lemma Family.add (f : Family F) (g : Family G) : Family (fun k t => F k t + G k t) := by
  obtain ⟨_,u,h,x⟩ := f.dom
  obtain ⟨_,v,j,y⟩ := g.dom
  exact ⟨fun k l => (f.reg k l).add (g.reg k l),_,u.add v,h.add j,
    fun k l t m => (norm_add_le _ _).trans (add_le_add (x k l t m) (y k l t m))⟩

lemma Family.mul (f : Family F) (g : Family G) : Family (fun k t => F k t * G k t) := by
  obtain ⟨_,u,h,x⟩ := f.dom
  obtain ⟨_,v,j,y⟩ := g.dom
  refine ⟨fun k l => (f.reg k l).mul (g.reg k l),_,u.mul v,h.mul j,fun k l t m => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (x k l t m) (y k l t m) (norm_nonneg _) ((norm_nonneg _).trans (x k l t m))

lemma Family.congr (f : Family F) (d : ∀ k∈small, ∀ t:ℝ, t<0 → G k t = F k t) : Family G := by
  obtain ⟨_,u,h,x⟩ := f.dom
  refine ⟨fun k l => (f.reg k l).congr (fun t m => d k l t m),_,u,h,fun k l t m => ?_⟩
  rw [d k l t m]
  exact x k l t m

lemma Family.bounded (r : ∀ k∈small, Bulk.Reg (F k)) {C : ℝ}
    (h : ∀ k ∈ small, ∀ t : ℝ, t<0 → ‖F k t‖ ≤ C) : Family F :=
  ⟨r,_,ExpTail.const C,continuousOn_const,h⟩

lemma Family.power (z : ℂ) : Family (fun _ => Bulk.power z) := by
  have r : ExpTail (fun x : ℝ => x^z.re) :=
    fun d hd => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ d hd
  refine ⟨fun _ _ t ht => (power_deriv z t ht).continuousAt.continuousWithinAt,_,r,
    continuousOn_id.rpow_const (fun _ h => Or.inl (mem_Ioi.mp h).ne'),fun _ _ t ht => ?_⟩
  exact (norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht) z).le
end MWZ.Quartic
