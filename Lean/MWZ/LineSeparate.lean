module
public import MWZ.LineLocal
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {n : ℕ} {p : Model} {P : Bool → Wave} (hp : Physical p P)
  {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G) (u : ∀ a, Uniform (G a))
  (a : Signs n) {e x k : ℝ} (he : 0<e) (hx : 0<x)

lemma split_line (p : Model) (P : Bool → Wave) (b : Bool) (t : ℝ) (hk : 0<k) :
    removed p P b k t = softScale p k * measured p P b k t + ((k:ℂ)^3)⁻¹ * particular p 1 t := by
  have z := ofReal_ne_zero.mpr hk.ne'
  have y : softScale p k ≠ 0 := cpow_ne_zero_iff.mpr (.inl z)
  rw [measured,mul_div_cancel₀ _ y,← analytic p hk,inv_mul_cancel_left₀ (pow_ne_zero 3 z),sub_add_cancel]

include hp f u he hx
lemma integral_decompose (hk : 0<k) :
    Spectrum.full (fun y => G a y * removed p P (a r) k (y r)) e x =
      softScale p k * Spectrum.full (fun y => G a y * measured p P (a r) k (y r)) e x +
      ((k:ℂ)^3)⁻¹ * Spectrum.full (fun y => G a y * particular p 1 (y r)) e x := by
  unfold Spectrum.full
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((measured_int hp r f u a he hx hk).const_mul _) ((pedestal_int r f u a he hx p).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Spectrum.weighted,split_line p P _ _ hk]
  ring

theorem separate (hk : 0<k) :
    integralLine p P G r e x k = softScale p k * arm p P G r e x k +
      ((k:ℂ)^3)⁻¹ * pedestal p G r e x := by
  simp only [integralLine,integral_decompose hp r f u _ he hx hk,Finset.sum_add_distrib,
    ← Finset.mul_sum,arm,pedestal]
end MWZ.External
