module
public import MWZ.EndRegions
/-! Recover a measurable function of the past regulator from an actual
finite-window average and the proven late endpoint limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Spectrum
variable {F : Cutoffs → ℂ}

def close (F : Cutoffs → ℂ) (t : ℝ) : ℂ :=
  if 0<t then limUnder pos0 (observation F t⁻¹) else 0

lemma obs_meas (r : SK.Regular F) {a : ℝ} (ha : 0<a) (h : a<1) :
    Measurable (fun e => observation F e a) := by
  have l := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_trans h.le
    (one_le_inv₀ ha |>.mpr h.le))).mp (r 1 a one_pos ha h)
  let g := fun t => weightAt 1 t * sampleAt F a t
  let z := l.aestronglyMeasurable.mk g
  let f (e t : ℝ) := (e:ℂ)^2 * exp ((1-(e:ℂ))*t) * z t
  have m : StronglyMeasurable (Function.uncurry f) :=
    (show Continuous (fun t : ℝ × ℝ => (t.1:ℂ)^2 * exp ((1-(t.1:ℂ))*t.2)) by
      fun_prop).stronglyMeasurable.mul
        (l.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have y : Measurable (fun e => ∫ t in Ioc a a⁻¹, f e t) :=
    (m.integral_prod_right' (ν := volume.restrict (Ioc a a⁻¹))).measurable
  have eq : (fun e => observation F e a) =
      fun e => damping e a⁻¹ * sampleAt F a a⁻¹ + ∫ t in Ioc a a⁻¹, f e t := by
    funext e
    unfold observation
    rw [InIn.average,intervalIntegral.integral_of_le (le_trans h.le ((one_le_inv₀ ha).mpr h.le))]
    apply congrArg (damping e a⁻¹ * sampleAt F a a⁻¹ + ·)
    apply integral_congr_ae
    filter_upwards [l.aestronglyMeasurable.ae_eq_mk] with t ht
    change g t = z t at ht
    unfold f
    rw [← ht]
    simp only [g,InIn.weightAt,ofReal_one,one_pow,one_mul]
    rw [show ((1:ℂ)-e)*t = -(e:ℂ)*t + t by ring,Complex.exp_add,neg_one_mul,
      Complex.exp_neg (t:ℂ)]
    have w := exp_ne_zero (t:ℂ)
    field_simp
  rw [eq]
  exact (show Continuous (fun e => damping e a⁻¹ * sampleAt F a a⁻¹) by
    unfold damping;fun_prop).measurable.add y

lemma close_meas {v : ℂ} (r : Reads F v) : Measurable (close F) := by
  obtain ⟨b,_,h,u⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨N,g⟩ := eventually_atTop.1 (u.eventually (Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)))
  have j : Tendsto (fun n : ℕ => b (n+N)) atTop pos0 :=
    u.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n N) tendsto_id)
  apply measurable_of_tendsto_metrizable (f := fun n t =>
    if 0<t then observation F t⁻¹ (b (n+N)) else 0)
  · intro n
    exact Measurable.ite measurableSet_Ioi
      ((obs_meas r.1 (h _) (g (n+N) (Nat.le_add_left _ _)).2).comp measurable_inv)
      measurable_const
  apply tendsto_pi_nhds.mpr
  intro t
  unfold close
  split
  next ht =>
    obtain ⟨_,L,f,_⟩ := r
    have a := f t⁻¹ (inv_pos.mpr ht)
    rw [a.limUnder_eq]
    exact a.comp j
  next => simp
lemma close_limit {v : ℂ} (r : Reads F v) : Tendsto (close F) atTop (𝓝 v) := by
  obtain ⟨_,L,g,k⟩ := r
  apply (k.comp tendsto_inv_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [close,ite_eq_left ht,(g _ (inv_pos.mpr ht)).limUnder_eq,Function.comp_apply]
end MWZ.Branch
