module
public import MWZ.RateRemote
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Remove the switch difference after the outer integration. The outer rate may vary, subject to a positive lower bound. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

variable {n : ℕ} {G : Weight n} {b d : ℝ} (hg : ∀ w, Order.acceptable w G)
    (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ) (a : Signs n)

lemma pay (hd : 0<d) {r : ℝ} (hr : 2*d ≤ r) (t : Times n) (o : Bool) :
    ‖Tilt.switch r t‖ ≤ ‖Tilt.switch d t‖ * weight d (t j) o := by
  simp only [Tilt.switch,weight,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,
    Real.exp_le_exp]
  have c := (norm_le_pi_norm t j).trans (Tilt.above t)
  rw [Real.norm_eq_abs] at c
  have h := mul_le_mul_of_nonneg_right hr ((abs_nonneg _).trans c)
  split <;> nlinarith [mul_le_mul_of_nonneg_left c hd.le,abs_nonneg (t j)]

include hl eq hg u in
theorem transfer (hb : b < 0) (hd : 0<d) (o : Bool)
    (R : ℝ → ℝ) (hR : ∀ᶠ e in pos0, 2*d ≤ R e) :
    Tendsto (fun e => remote b (R e) G j w a o (Branch.mixedTest p k l q y a₀ v e))
      pos0 (𝓝 0) := by
  let H : Times n → ℂ := fun t => Tilt.tilt d G a t * Bulk.power (Δ w) (t j)
  let m := Window.base (Span.past b) n
  have h := (amount_limit p hl eq q y a₀ v hd).const_mul (∫ t, ‖H t‖ ∂m)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [Ioo_mem_nhdsGT one_pos,hR] with e he hr
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((outer_int hg u j w a hb hd).norm.mul_const _) (.of_forall fun t => ?_)
  have s := bound p hl eq q y a₀ v hd he.1 he.2.le b (t j) o
  simp only [H,Tilt.tilt,norm_mul,sliced]
  calc
    _ ≤ ‖Tilt.switch d t‖ * weight d (t j) o * ‖G a t‖ * ‖Bulk.power (Δ w) (t j)‖ *
        ‖∫ x in domain b (t j) o, Branch.mixedTest p k l q y a₀ v e x ∂space‖ := by
        gcongr; exact pay j hd hr t o
    _ = ‖Tilt.switch d t‖ * ‖G a t‖ * ‖Bulk.power (Δ w) (t j)‖ *
        (weight d (t j) o * ‖∫ x in domain b (t j) o, Branch.mixedTest p k l q y a₀ v e x ∂space‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)
end MWZ.Rate
