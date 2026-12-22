module
public import MWZ.SpanTotal
/-! Average over one initial time for all the later vertices.
The radius is the maximal lookback, also for the two-vertex half. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split
variable {n : ℕ} {x t e : ℝ} (hx : 0<x)
def win (hx : 0<x) (ht : 0<t) :=
  restrictTo (-t) (-x) (neg_lt_zero.mpr ht) (neg_lt_zero.mpr hx)
def finite (hx : 0<x) := win hx (inv_pos.mpr hx)

lemma gate {y : Times n} (hy : y ∈ Span.region (-x) n) (ht : 0<t) :
    ‖y‖ ≤ t ↔ y ∈ box (win hx ht) n := by
  rw [pi_norm_le_iff_of_nonneg ht.le]
  constructor
  · intro u i _
    exact ⟨neg_le.mp ((neg_le_abs _).trans (u i)),hy i (mem_univ i)⟩
  · intro u i
    rw [Real.norm_eq_abs,abs_of_neg ((hy i (mem_univ i) : y i ≤ -x).trans_lt (neg_lt_zero.mpr hx))]
    exact neg_le.mp (u i (mem_univ _)).1

lemma gate_range (r : Fin n) {y : Times n} (hy : y ∈ box (finite hx) n) :
    ‖y‖ ∈ Icc x x⁻¹ := by
  have lo : y r ≤ -x := (hy r (mem_univ _)).2
  have u : y ∈ Span.region (-x) n := fun i _ => (hy i (mem_univ _)).2
  refine ⟨?_,(gate hx u (inv_pos.mpr hx)).mpr hy⟩
  exact (le_neg.mp lo).trans ((neg_le_abs _).trans (norm_le_pi_norm y r))

def wedge (e : ℝ) (F : Times n → ℂ) (t : ℝ) (y : Times n) : ℂ :=
  if ‖y‖ ≤ t then weightAt e t * F y else 0

lemma inner (e : ℝ) (F : Times n → ℂ) (ht : 0<t) (u : t ≤ x⁻¹) :
    (∫ y, wedge e F t y ∂Window.base (window (finite hx)) n) =
       weightAt e t * ∫ y, F y ∂Window.base (window (win hx ht)) n := by
  rw [← Span.cut (finite hx),← Span.cut (win hx ht)]
  change (∫ y in box (finite hx) n, wedge e F t y ∂Window.base (Span.past (-x)) n) =
    weightAt e t * ∫ y in box (win hx ht) n, F y ∂Window.base (Span.past (-x)) n
  rw [← integral_const_mul]
  have g : box (win hx ht) n ⊆ box (finite hx) n := by
    intro y hy i hi
    exact ⟨(neg_le_neg u).trans (hy i hi).1,(hy i hi).2⟩
  rw [← inter_eq_self_of_subset_right g,← setIntegral_indicator (Span.box_ms _)]
  apply setIntegral_congr_fun (Span.box_ms _)
  intro y hy
  have r : y ∈ Span.region (-x) n := fun i _ => (hy i (mem_univ _)).2
  by_cases v : ‖y‖ ≤ t
  · rw [wedge,ite_eq_left v,indicator_of_mem ((gate hx r ht).mp v)]
  · rw [wedge,ite_eq_right v,indicator_of_notMem (mt (gate hx r ht).mpr v)]

lemma outer (e : ℝ) (F : Times n → ℂ) {y : Times n} (hy : ‖y‖ ∈ Icc x x⁻¹) :
    (∫ t in Icc x x⁻¹, wedge e F t y) =
       (damping e ‖y‖ - damping e x⁻¹) * F y := by
  have a : (fun t => wedge e F t y) =
      (Ici ‖y‖).indicator (fun t => weightAt e t * F y) := by ext t : 1; rfl
  have b : Icc x x⁻¹ ∩ Ici ‖y‖ = Icc ‖y‖ x⁻¹ := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hy.1.trans h.1,h.2⟩,h.1⟩⟩
  have c : Continuous (fun t => -weightAt e t) := by unfold weightAt;fun_prop
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => damping_deriv e t) (c.intervalIntegrable ‖y‖ x⁻¹)
  rw [intervalIntegral.integral_neg] at u
  rw [a,setIntegral_indicator measurableSet_Ici,b,integral_mul_const,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.2,← neg_sub,← u,neg_neg]

lemma int (e : ℝ) (F : Times n → ℂ)
    (g : Integrable F (Window.base (window (finite hx)) n)) :
    Integrable (Function.uncurry (wedge e F))
      ((volume.restrict (Icc x x⁻¹)).prod (Window.base (window (finite hx)) n)) := by
  have a : Continuous (weightAt e) := by unfold weightAt; fun_prop
  have k : MeasurableSet {z : ℝ × Times n | ‖z.2‖ ≤ z.1} :=
    measurableSet_le measurable_snd.norm measurable_fst
  exact ((a.integrableOn_Icc (μ := volume) (a := x) (b := x⁻¹)).mul_prod g).indicator k
end MWZ.Spectrum
