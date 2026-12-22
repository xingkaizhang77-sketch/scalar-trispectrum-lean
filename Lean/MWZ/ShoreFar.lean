module
public import MWZ.ShoreWings
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Only the compact part of the later nonderivative vertex can affect the common endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

def distant := {t : Times 1 | t 0 < -1}
lemma dms : MeasurableSet distant := measurableSet_lt (measurable_pi_apply _) measurable_const
variable {δ : ℝ} (hd : 0<δ) {G : Weight 1}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (w : ℝ) {V : ℝ → Wave} (H : Ready V)

include hd hg u in
lemma distant_int : IntegrableOn (Tilt.signed (δ/2) 0 G 0) distant (Window.base Tilt.allTime 1) := by
  apply IntegrableOn.mono_set (t:=Span.region (-1) 1)
  · rw [IntegrableOn,Tilt.open_at _ (by norm_num : (-1:ℝ)<0)]
    unfold Tilt.signed Tilt.signedEnd
    simp only [Finset.mul_sum,← mul_assoc]
    exact integrable_finsetSum _ fun a _ => Rate.outer_int hg u 0 0 a (by norm_num) (half_pos hd)
  intro t ht i _
  fin_cases i
  exact le_of_lt (show t 0 < -1 from ht)

include H hd hg u in
theorem distance :
    Good (fun x => ∫ t in distant, integr δ G 0 w V x t ∂Window.base Tilt.allTime 1) := by
  have g := distant_int hd hg u
  obtain ⟨M,m⟩ := major (G:=G) hd 0 w H
  have f := convert_row hd hg u 0 w H
  have mr : ∀ᶠ x in Wedge.joint, ∀ᵐ t ∂(Window.base Tilt.allTime 1).restrict distant,
      ‖integr δ G 0 w V x t‖ ≤ ‖Tilt.signed (δ/2) 0 G 0 t‖ * M :=
    m.mono fun _ hm => ae_restrict_of_ae hm
  have i := g.norm.mul_const M
  let U := integr δ G 0 w V
  let ν := (Window.base Tilt.allTime 1).restrict distant
  constructor
  · have z : Tendsto (fun x => ∫ t, U x t ∂ν) Wedge.joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (f.mono fun _ r => r.1.integrableOn.aestronglyMeasurable) mr i ?_
      filter_upwards [ae_restrict_of_ae (μ:=Window.base Tilt.allTime 1) (s:=distant) (Tilt.support 1)] with t ht
      have y := (H.near _ (ht 0)).const_mul (Tilt.signed δ w G 0 t)
      rw [mul_zero] at y
      apply y.congr'
      filter_upwards [Wedge.bt.eventually (inside ht)] with x hx
      simp only [U,integr,indicator_of_mem hx]
    rw [integral_zero] at z
    exact z
  unfold Inner.finishes
  filter_upwards [f.curry,mr.curry,self_mem_nhdsWithin] with h hh mh pos
  let L := fun t => limUnder future (fun b => U (h,b) t)
  have z : Tendsto (fun b => ∫ t, U (h,b) t ∂ν) future (𝓝 (∫ t, L t ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (hh.mono fun _ r => r.1.integrableOn.aestronglyMeasurable) mh i ?_
    filter_upwards [ae_restrict_of_ae (μ:=Window.base Tilt.allTime 1) (s:=distant) (Tilt.support 1)] with t ht
    apply Inner.has.out
    obtain ⟨l,lt⟩ := H.closes _ (mul_neg_of_pos_of_neg (mem_Ioi.mp pos) (ht 0))
    refine ⟨_,((lt.comp (Wedge.one (mem_Ioi.mp pos))).const_mul (Tilt.signed δ w G 0 t)).congr' ?_⟩
    filter_upwards [inside ht] with b hb
    simp only [U,integr,indicator_of_mem hb,Function.comp_apply]
  exact ⟨_,z⟩

def short (x : ℝ × ℝ) := Window.base (window (Wedge.W (-1) x.2)) 1
def face (δ : ℝ) (G : Weight 1) (w : ℝ) (V : ℝ → Wave) (x : ℝ × ℝ) :=
  fun t : Times 1 => Tilt.signed δ w G 0 t * V (x.1*x.2) (x.1*t 0)

include H hd hg u in
lemma split_row :
    (∀ᶠ x in Wedge.joint, Integrable (face δ G w V x) (short x)) ∧
    Good (fun x => row δ G 0 w V x - ∫ t, face δ G w V x t ∂short x) := by
  have e : ∀ᶠ x in Wedge.joint,
      Integrable (face δ G w V x) (short x) ∧
      (∫ t in distant, integr δ G 0 w V x t ∂Window.base Tilt.allTime 1) =
        row δ G 0 w V x - ∫ t, face δ G w V x t ∂short x := by
    filter_upwards [convert_row hd hg u 0 w H,Wedge.start] with x h hx
    have z : distantᶜ ∩ Span.region x.2 1 = box (Wedge.W (-1) x.2) 1 := by
      rw [Wedge.window_eq (by norm_num) hx.2]
      ext t
      change (¬t 0 < -1) ∧ (∀ i : Fin 1, i ∈ univ → t i ≤ x.2) ↔
        (∀ i : Fin 1, i ∈ univ → t i ∈ Icc (-1) x.2)
      simp [Fin.forall_fin_one]
    have m := h.1.integrableOn (s:=distantᶜ)
    have a := integral_add_compl dms h.1
    rw [h.2] at a
    simp only [integr,IntegrableOn,integrable_indicator_iff (measure x.2 1),
      integral_indicator (measure x.2 1),Measure.restrict_restrict (measure x.2 1),
      inter_comm (Span.region x.2 1),z,Tilt.cut_eq] at m a
    rw [integr, setIntegral_indicator (measure x.2 1)]
    exact ⟨m,eq_sub_of_add_eq a⟩
  exact ⟨e.mono fun _ r => r.1,(distance hd hg u w H).congr (e.mono fun _ r => r.2)⟩
end MWZ.Shore
