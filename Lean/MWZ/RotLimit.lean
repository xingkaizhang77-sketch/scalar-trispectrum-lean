module
public import MWZ.RotSum
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



def integrand (u : N4) : Wave := fun t => u.f t/(t:ℂ)^4
lemma N4.regular (u : N4) : Reg (integrand u) :=
  u.reg.div (continuous_ofReal.pow 4).continuousOn
    (fun _t ht => pow_ne_zero 4 (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))

theorem no_pole (u : N4) : bounded (integrand u) := by
  obtain ⟨C,_,h⟩ := u.est.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [h.bound,self_mem_nhdsWithin] with t ht hn
  simp only [integrand,norm_div,norm_pow,norm_real,norm_one,mul_one]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr (mem_Iio.mp hn).ne) 4)).mpr
  simpa only [norm_pow] using ht

theorem ordinary_integrable (u : N4) {a : ℝ} (ha : a < 0) :
    IntervalIntegrable (integrand u) volume a 0 := by
  obtain ⟨C,_,h⟩ := (no_pole u).exists_pos
  obtain ⟨b,hb,H⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h.bound
  apply ((u.regular.mono (negInterval ha hb)).intervalIntegrable).trans
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
  have w : IntegrableOn (fun _ : ℝ => C) (Ioo b 0) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp intervalIntegrable_const)
  apply w.mono' ((u.regular.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa using H ht

def norm4 (α Λ : ℝ) (p q r s : Vec) : ℂ :=
  I*(α:ℂ)^2/(Λ:ℂ)^4*extNorm (mag p)*extNorm (mag q)*extNorm (mag r)*extNorm (mag s)

/-- Latest-time representation at the fixed tree order. b is shared by
the entire graph. The value at zero is an ordinary convergent integral. -/
def rotated4 (S : Setup) (α Λ : ℝ) (p q r s : Vec) (b : ℝ) :=
  norm4 α Λ p q r s * ∫ t in S.a..b, integrand (allTrees S p q r s) t

theorem rotated4_limit (S : Setup) (α Λ : ℝ) (p q r s : Vec) :
    Tendsto (rotated4 S α Λ p q r s) future (𝓝 (rotated4 S α Λ p q r s 0)) := by
  have i := ordinary_integrable (allTrees S p q r s) S.ha
  have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := S.a)
    (b₂ := 0) (a := S.a) (f := integrand (allTrees S p q r s)) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right S.ha.le] using i)).tendsto
  exact (e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT S.ha))).const_mul _

end MWZ.Late
