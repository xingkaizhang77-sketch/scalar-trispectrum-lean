module
public import MWZ.CrossPart
public import MWZ.CrossFar
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (distant dms short Ready growth_mask)
variable {G : Weight 1} (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (w : ℝ) {V : ℝ → Wave} (H : Ready V)

include H hg u in
lemma split_row (g : Moment.decay V) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
      Part (fun x => Shore.row (Moment.path m c x.1) (Even.mask G 0 true) 0 w V x)
      (fun x => Shore.face (Moment.path m c x.1) (Even.mask G 0 true) w V x) := by
  filter_upwards [far u w g,eventually_gt_atTop 1] with m r hm c hc
  let J := Even.mask G 0 true
  have t := convert_row hm hc (fun W => Even.mask_reg W true 0 (hg W)) (growth_mask 0 u true) 0 w H
  have e : ∀ᶠ x in Wedge.joint,
      Integrable (Shore.face (Moment.path m c x.1) J w V x) (short x) ∧
      (∫ t in distant, Shore.integr (Moment.path m c x.1) J 0 w V x t ∂Window.base Tilt.allTime 1) =
        Shore.row (Moment.path m c x.1) J 0 w V x - ∫ t, Shore.face (Moment.path m c x.1) J w V x t ∂short x := by
    filter_upwards [t,Wedge.start] with x h hx
    have z : distantᶜ ∩ Span.region x.2 1 = box (Wedge.W (-1) x.2) 1 := by
      rw [Wedge.window_eq (by norm_num) hx.2]
      ext t
      change (¬t 0 < -1) ∧ (∀ i : Fin 1, i ∈ univ → t i ≤ x.2) ↔
        (∀ i : Fin 1, i ∈ univ → t i ∈ Icc (-1) x.2)
      simp [Fin.forall_fin_one]
    have m := h.1.integrableOn (s:=distantᶜ)
    have a := integral_add_compl dms h.1
    rw [h.2] at a
    simp only [Shore.integr,IntegrableOn,integrable_indicator_iff (Shore.measure x.2 1),
      integral_indicator (Shore.measure x.2 1),Measure.restrict_restrict (Shore.measure x.2 1),
      inter_comm (Span.region x.2 1),z,Tilt.cut_eq] at m a
    rw [Shore.integr, setIntegral_indicator (Shore.measure x.2 1)]
    exact ⟨m,eq_sub_of_add_eq a⟩
  refine ⟨e.mono fun _ r => r.1,(r c hc).congr ?_⟩
  filter_upwards [e,Shore.eventual] with x hx a
  rw [← hx.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem dms] with y hy
  have b : y ∈ Span.region x.2 1 := by
    intro i _
    fin_cases i
    exact ((show y 0 < -1 from hy).trans a.2.1).le
  rw [Shore.integr,indicator_of_mem b]
  rfl

end MWZ.Cross
