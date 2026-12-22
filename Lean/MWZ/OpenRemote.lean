module
public import MWZ.OpenFour
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Remove the remaining common damping after the initial surface, before taking the final surface to zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) {n : ℕ} {G : Weight n}
variable (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ)
  (a : Signs n) {δ : ℝ} (hδ : 0<δ)

abbrev scan := pos0.curry (atBot : Filter ℝ)

lemma tilt_open (t : Times n) (δ : ℝ) :
    Tendsto (fun e => Tilt.tilt (e+δ) G a t) pos0 (𝓝 (Tilt.tilt δ G a t)) := by
  have h : Continuous (fun e => Tilt.tilt (e+δ) G a t) := by
    unfold Tilt.tilt Tilt.switch
    fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

def final (b δ : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (a : Signs n) (V : Wave) :=
  ∫ t, (Tilt.tilt δ G a t * Bulk.power (Δ w) (t j)) * V (t j)
    ∂Window.base (Span.past b) n

include hg u hδ in
lemma converge (F : ℝ → Wave) (V : Wave) (h : Tame pos0 true F V)
    (hm : ∀ᶠ e in pos0, AEStronglyMeasurable (fun t => (Tilt.tilt (e+δ) G a t *
      Bulk.power (Δ w) (t j)) * F e (t j)) (Window.base (Span.past W.b) n)) :
    Tendsto (fun e => final W.b (e+δ) G j w a (F e)) pos0
      (𝓝 (final W.b δ G j w a V)) := by
  obtain ⟨M,hM⟩ := h.bound (half_pos hδ)
  refine tendsto_integral_filter_of_dominated_convergence _ hm ?_
    ((Rate.outer_int hg u j w a W.hb (half_pos hδ)).norm.mul_const M) ?_
  · filter_upwards [self_mem_nhdsWithin,hM] with e he H
    refine .of_forall fun t => ?_
    have d := Rate.pay j (half_pos hδ) (show 2*(δ/2) ≤ e+δ by linarith [mem_Ioi.mp he]) t true
    simp only [Tilt.tilt,norm_mul]
    calc
      _ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight (δ/2) (t j) true * ‖G a t‖ *
          ‖Bulk.power (Δ w) (t j)‖ * ‖F e (t j)‖ := by gcongr
      _ = ‖Tilt.switch (δ/2) t‖ * ‖G a t‖ * ‖Bulk.power (Δ w) (t j)‖ *
          (Rate.weight (δ/2) (t j) true * ‖F e (t j)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (H (t j)) (by positivity)
  exact .of_forall fun t => ((tilt_open (G:=G) a t δ).mul_const _).mul (h.limit _)

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
include hb hg u hδ in
theorem traced :
    Tendsto (fun d : ℝ × ℝ => Rate.boxValue (Sector.clip W d.2) (d.1+δ) G j w a true
      (Rate.source p q y a₀ v d.1 true k l)) scan
      (𝓝 (final W.b δ G j w a (edge (b:=W.b) p hl eq q y a₀ v true))) := by
  let F := fun e => Rate.source p q y a₀ v e true k l
  have h : Tame pos0 true (fun e => Rate.sliced (F e) W.b true)
      (edge (b:=W.b) p hl eq q y a₀ v true) := by
    simp only [F,shared]
    exact piece_limit p hl eq q y a₀ v (fixed hb).doubled true
  have hF : ∀ᶠ e in pos0, 0 < e+δ ∧ Integrable (F e) Rate.space := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    exact ⟨add_pos he.1 hδ, Rate.source_int p hl eq q y a₀ v e true he.1 he.2.le⟩
  apply cascade (converge W hg u j w a hδ _ _ h (hF.mono fun _ d =>
    (Rate.remote_int hg u j w a W.hb d.1 true d.2).aestronglyMeasurable))
  exact hF.mono fun _ d => Rate.box_limit W hg u d.1 j w a true d.2
end MWZ.OpenEnd
