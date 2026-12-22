module
public import MWZ.SpanEnvelope
/-! The conformal measure on the negative half-line ending at a strictly
negative surface is finite. Truncate it only on the past side. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology Pointwise
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split
variable (w : Cutoffs) {n : ℕ} {h : ℝ}

def past (b : ℝ) := (volume.restrict (Iic b)).withDensity (fun t => ENNReal.ofReal (Dyson.scale t^4))

lemma total {b : ℝ} (hb : b < 0) : IsFiniteMeasure (past b) := by
  have k := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4:ℝ)<(-1)) (neg_pos.mpr hb)).comp_neg
  have y : -(Ioi (-b)) = Iio b := by ext t; simp
  rw [y] at k
  have g : IntegrableOn (fun t => Dyson.scale t^4) (Iic b) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr
    refine k.congr_fun ?_ measurableSet_Iio
    intro t ht
    have u := (mem_Iio.mp ht).trans hb
    change (-t)^(-(4:ℝ)) = _
    rw [Real.rpow_neg (by linarith : 0 ≤ -t),Real.rpow_ofNat]
    change ((-t)^4)⁻¹ = (-1/t)^4
    rw [show -1/t = (-t)⁻¹ by ring, inv_pow]
  exact isFiniteMeasure_withDensity g.lintegral_lt_top.ne

def region (b : ℝ) (n : ℕ) := univ.pi (fun _ : Fin n => Iic b)
lemma supp (b : ℝ) (hb : b < 0) : ∀ᵐ y ∂base (past b) n, y ∈ region b n := by
  have := total hb
  have t : ∀ᵐ t ∂past b, t ∈ Iic b :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Iic)
  have u : ∀ᵐ y ∂base (past b) n, ∀ i, y i ∈ Iic b := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => past b) i).ae t
  exact u.mono fun _ hy i _ => hy i

lemma cut : (base (past w.b) n).restrict (box w n) = base (window w) n := by
  have := total w.hb
  rw [Window.base,box,Measure.restrict_pi_pi]
  have g : (past w.b).restrict (Icc w.a w.b) = window w := by
    rw [past,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict_of_subset
      (show Icc w.a w.b ⊆ Iic w.b from fun _ u => u.2)]
    rfl
  exact congrArg (fun μ => Window.base μ n) g

lemma box_ms : MeasurableSet (box w n) := MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma include_at (t : Times n) (ht : t ∈ region w.b n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0<h, t ∈ box (stretchBack w hh) n := by
  have g : ∀ i, ∀ᶠ h in 𝓝[>] (0:ℝ), w.a < h*t i := fun i =>
    (Mean.towards ((ht i (mem_univ i) : t i ≤ w.b).trans_lt w.hb)).eventually
      (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds w.ha))
  filter_upwards [eventually_all.mpr g] with h hh
  intro hp i _
  exact ⟨(div_le_iff₀' hp).mpr (hh i).le,ht i (mem_univ i)⟩

lemma large (hh : 0<h) (t : Times n) (ht : t ∈ region w.b n)
    (u : t ∉ box (stretchBack w hh) n) : h⁻¹ ≤ ‖t‖/(-w.a) := by
  apply le_of_not_gt
  intro v
  apply u
  intro i _
  refine ⟨?_,ht i (mem_univ i)⟩
  change w.a/h ≤ t i
  have e := (div_lt_iff₀ (neg_pos.mpr w.ha)).mp v
  have f : -t i ≤ ‖t‖ := (neg_le_abs _).trans (norm_le_pi_norm t i)
  rw [div_eq_mul_inv]
  linarith
end MWZ.Span
