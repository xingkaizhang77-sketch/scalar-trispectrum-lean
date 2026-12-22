module
public import MWZ.OpenOrder
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Opposite end at positive residual damping and fixed upper time. Both placements and both charge orientations are allowed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) {n : ℕ} {G : Weight n}
variable (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ)
  (a : Signs n) {δ : ℝ} (hδ : 0<δ)

lemma exhaust {f : Times n → ℂ} (h : Integrable f (Window.base (Span.past W.b) n)) :
    Tendsto (fun x => ∫ t, f t ∂Window.base (window (Sector.clip W x)) n)
      atBot (𝓝 (∫ t, f t ∂Window.base (Span.past W.b) n)) := by
  let H := fun x => (box (Sector.clip W x) n).indicator f
  suffices Tendsto (fun x => ∫ t, H x t ∂Window.base (Span.past W.b) n)
      atBot (𝓝 (∫ t, f t ∂Window.base (Span.past W.b) n)) by
    refine this.congr' (.of_forall fun x => ?_)
    rw [show W.b=(Sector.clip W x).b from rfl]
    unfold H
    rw [integral_indicator (Span.box_ms _),Span.cut]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun x =>
    (h.indicator (Span.box_ms _)).aestronglyMeasurable) ?_ h.norm ?_
  · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
  filter_upwards [Rate.clip_ae W] with t ht
  exact tendsto_const_nhds.congr' (ht.mono fun _ hx => (indicator_of_mem hx f).symm)

def right (b δ w : ℝ) (G : Weight n) (j : Fin n) :=
  ∑ a : Signs n, final b δ G j w a (fun _ => 1)

include hg u hδ in
theorem right_limit :
    Tendsto (fun d : ℝ × ℝ => Switch.signed (Sector.clip W d.2) (d.1+δ) w G j)
      scan (𝓝 (right W.b δ w G j)) := by
  unfold Switch.signed right
  apply tendsto_finsetSum
  intro a _
  have h : Tame pos0 true (fun _ _ => 1) (fun _ => 1) := by
    refine ⟨fun _ => tendsto_const_nhds, fun {r} hr => ⟨1,.of_forall fun _ c => ?_⟩⟩
    simpa using (Rate.weights hr c true).2
  have g := converge W hg u j w a hδ _ _ h (by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact ((Rate.outer_int hg u j w a W.hb (add_pos (mem_Ioi.mp he) hδ)).mul_const 1).aestronglyMeasurable)
  apply cascade g
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [final,mul_one]
  exact exhaust W (Rate.outer_int hg u j w a W.hb (add_pos (mem_Ioi.mp he) hδ))

variable (p : Model) {i l : Vec} (hi : 0<mag i) (hl : 0<mag l) (q t : Bool)

def latter (b δ : ℝ) (i l : Vec) :=
  ∑ z : Order.Tag, Tilt.sumEnd p (!q) i l (fun _ => right b δ (index p.m t)) z

include hi hl hδ in
theorem latter_limit :
    Tendsto (fun d : ℝ × ℝ => Switch.fold (Sector.clip W d.2) p (d.1+δ) i l q t)
      scan (𝓝 (latter p q t W.b δ i l)) := by
  unfold Switch.fold latter
  apply tendsto_finsetSum
  intro z _
  rcases z with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Bool.not_not]
  · exact right_limit W (fun X => direct_reg X p _ _ _ _) (direct_growth p hl hi _ _) 0 _ hδ
  · exact right_limit W (fun X => mix_reg X p _ _ hl _ _) (mixed_growth p hl hi _ _) 0 _ hδ
  exact right_limit W (fun X => mix_reg X p _ _ hi _ _) (mixed_growth p hi hl _ _) 0 _ hδ
end MWZ.OpenEnd
