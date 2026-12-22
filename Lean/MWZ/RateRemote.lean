module
public import MWZ.RateBound
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Convolution with a remote vertex at any strictly negative final time. No uniformity in the remote damping is assumed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

variable {n : ℕ}

def sliced (F : Times 2 → ℂ) (b : ℝ) (o : Bool) (c : ℝ) :=
  ∫ t in domain b c o, F t ∂space

lemma sliced_meas {F : Times 2 → ℂ} (h : Integrable F space) (b : ℝ) (o : Bool) :
    StronglyMeasurable (sliced F b o) := by
  have : SigmaFinite space := by unfold space Window.base; infer_instance
  let S := {z : ℝ × Times 2 | z.2 ∈ domain b z.1 o}
  have s : MeasurableSet S := by cases o <;> simp [S,domain] <;> measurability
  let g := h.aestronglyMeasurable
  have j := ((g.stronglyMeasurable_mk.comp_measurable
    (measurable_snd : Measurable (@Prod.snd ℝ (Times 2)))).indicator s).integral_prod_right'
      (ν := space)
  convert j using 1
  funext c
  rw [sliced,← integral_indicator (domain_ms b c o)]
  apply integral_congr_ae
  filter_upwards [g.ae_eq_mk] with x hx
  simp only [indicator,S,mem_ofPred_eq,Function.comp_apply,hx]

def remote (b r : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (a : Signs n) (o : Bool)
    (F : Times 2 → ℂ) :=
  ∫ t, (Tilt.tilt r G a t * Bulk.power (Δ w) (t j)) * sliced F b o (t j)
    ∂Window.base (Span.past b) n

variable {G : Weight n} {b r : ℝ} (hg : ∀ w, Order.acceptable w G)
    (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ) (a : Signs n)

include hg u in
theorem outer_int (hb : b<0) (hr : 0<r) :
    Integrable (fun t => Tilt.tilt r G a t * Bulk.power (Δ w) (t j))
      (Window.base (Span.past b) n) := by
  have t := Spectrum.integrable (moment_reg w j (fun x => Tilt.regular hr.le (hg x)) a)
    ((Tilt.control (G := G) hr.le (u a)).mul (Spectrum.power j w)) hr (neg_pos.mpr hb)
  rw [← Tilt.tilt_aux hr.le]
  rw [neg_neg] at t
  simp only [Span.damp,mul_assoc]
  exact t

include hg u in
theorem remote_int (hb : b<0) (hr : 0<r) (o : Bool) {F : Times 2 → ℂ} (h : Integrable F space) :
    Integrable (fun t => (Tilt.tilt r G a t * Bulk.power (Δ w) (t j)) * sliced F b o (t j))
      (Window.base (Span.past b) n) := by
  have g := outer_int hg u j w a hb hr
  apply (g.norm.mul_const (∫ t, ‖F t‖ ∂space)).mono'
  · exact g.aestronglyMeasurable.mul (((sliced_meas h b o).comp_measurable
      (measurable_pi_apply j)).aestronglyMeasurable)
  refine .of_forall fun t => ?_
  rw [norm_mul,sliced,← integral_indicator (domain_ms _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le h.norm (.of_forall fun _ => norm_indicator_le_norm_self _ _))
    (norm_nonneg _)
end MWZ.Rate
