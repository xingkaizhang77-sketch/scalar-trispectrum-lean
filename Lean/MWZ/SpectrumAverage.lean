module
public import MWZ.SpectrumGate
/-! A finite-window Fubini identity for any number of later vertices. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split
variable {n : ℕ} {x t e : ℝ} (hx : 0<x) (u : x<1) (e : ℝ)
    (F : Times n → ℂ)
def integral (w : Cutoffs) := ∫ t, F t ∂Window.base (window w) n

lemma middle (ht : t ∈ Icc x x⁻¹) :
    weightAt e t * sampleAt (integral F) x t =
    ∫ y, wedge e F t y ∂Window.base (window (finite hx)) n := by
  have a := hx.trans_le ht.1
  rw [inner hx e F a ht.2,sampleAt,dite_eq_left (And.intro hx a)]
  rfl

lemma finite_reg (g : ∀ w, Integrable F (Window.base (window w) n)) :
    SK.Regular (integral F) := by
  intro d b _ hb hs
  have y : b ≤ b⁻¹ := hs.le.trans ((one_le_inv₀ hb).mpr hs.le)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le y]
  apply (int hb d F (g _)).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (middle hb d F ht).symm

include u in
theorem average_eq (r : Fin n) (g : Integrable F (Window.base (window (finite hx)) n)) :
    observation (integral F) e x =
    ∫ y, damping e ‖y‖ * F y ∂Window.base (window (finite hx)) n := by
  have y : x ≤ x⁻¹ := u.le.trans ((one_le_inv₀ hx).mpr u.le)
  let μ := Window.base (window (finite hx)) n
  have j := int hx e F g
  have h : (∫ t in x..x⁻¹, weightAt e t * sampleAt (integral F) x t) =
      ∫ z, (∫ t in Icc x x⁻¹, wedge e F t z) ∂μ := by
    rw [intervalIntegral.integral_of_le y,← integral_Icc_eq_integral_Ioc,
      ← integral_integral_swap (f := wedge e F) j]
    exact setIntegral_congr_fun measurableSet_Icc (fun _ ht => middle hx e F ht)
  have m : sampleAt (integral F) x x⁻¹ = ∫ z, F z ∂μ := by
    rw [sampleAt,dite_eq_left (And.intro hx (inv_pos.mpr hx))]
    rfl
  have a : Integrable (fun z => ∫ t in Icc x x⁻¹, wedge e F t z) μ := j.integral_prod_right
  rw [observation,InIn.average,h,m,← integral_const_mul,← integral_add (g.const_mul _) a]
  apply integral_congr_ae
  filter_upwards [box_mem (finite hx)] with z hz
  rw [outer e F (gate_range hx r hz)]
  ring
end MWZ.Spectrum
