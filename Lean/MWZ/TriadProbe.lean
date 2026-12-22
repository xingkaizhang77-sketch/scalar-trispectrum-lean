module
public import MWZ.TriadModes
/-! The frequency extraction commutes with integration against the
hard weight on a fixed outer window. Handles both reversed signs. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Spectrum MWZ.External MWZ.Window Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {v : ℝ} (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : v^2 = p.m^2) (b : Bool) {D : Set ℝ} (md : MeasurableSet D) (hd : D ⊆ Iio 0)
    (W : Wave) (hw : IntegrableOn (fun t => W t * Bulk.power (3/2) t) D)

def test (p : Model) (b : Bool) (D : Set ℝ) (W : Wave) (k : ℝ) :=
  ∫ t in D, W t * centered p b t k

include md hd hw in
lemma envelope (v : ℝ) :
    IntegrableOn (fun t => W t * Bulk.power (Δ v) t) D := by
  have y : Bulk.Reg (Bulk.power (Δ v)) :=
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  have r : Bulk.Reg (Bulk.power (3/2)) :=
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  have z : ∀ t ∈ D, Bulk.power (3/2) t ≠ 0 :=
    fun t ht => cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (hd ht)).ne'))
  apply hw.norm.mono'
  · apply (hw.aestronglyMeasurable.mul (((y.mono hd).div (r.mono hd) z).aestronglyMeasurable md)).congr
    filter_upwards [ae_restrict_mem md] with t ht
    change W t * _ * (_ / _) = _
    rw [mul_assoc,mul_div_cancel₀ _ (z t ht)]
  filter_upwards [ae_restrict_mem md] with t ht
  simp only [norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (hd ht)),
    Δ,ix,add_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,le_refl]

include hp ha hv md hd hw in
theorem weighted :
    Tendsto (sample v (test p b D W)) pos0
      (𝓝 (Triad.factor p v * ∫ t in D, W t * Bulk.power (Δ v) t)) := by
  have m : 0<p.m := Action.mu_pos p.principal
  obtain ⟨z,j⟩ := global_limit p.l p.m p.c (hp.growth b) (hp.asymptote b) md hd W hw
  apply identify (B := Triad.factor p (-v) * ∫ t in D, W t * Bulk.power (Δ (-v)) t)
    (show v ≠ 0 by intro g;rw [g] at hv;nlinarith)
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have g : Integrable (fun a => tone v k * Triad.factor p v * (W a * Bulk.power (Δ v) a) +
      tone (-v) k * Triad.factor p (-v) * (W a * Bulk.power (Δ (-v)) a)) (volume.restrict D) :=
    ((envelope md hd W hw v).const_mul _).add ((envelope md hd W hw (-v)).const_mul _)
  rw [eq_sub_iff_add_eq,test,← mul_assoc,← mul_assoc (tone (-v) k),← integral_const_mul,
    ← integral_const_mul,← integral_add ((envelope md hd W hw v).const_mul _)
      ((envelope md hd W hw (-v)).const_mul _),← integral_add (z k hk) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem md] with t ht
  simp only [resolve hp ha hv b (hd ht) (mem_Ioi.mp hk)]
  ring
end MWZ.Triad
