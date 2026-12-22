module
public import MWZ.RimPath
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
open MWZ.Shore (Ready integr row measure)
variable {n : ℕ} {m : ℕ} (hm : 1<m) {c : ℝ} (hc : 0<c) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (w : ℝ) {V : ℝ → Wave} (H : Ready V)

lemma pay {h δ : ℝ} (hh : 0<h) (h1 : h≤δ/2) (t : Times n) (hd : 0<δ) :
    ‖Tilt.switch δ t‖ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight 1 (h*t j) true := by
  have l : Rate.weight (δ/2) (t j) true ≤ Rate.weight 1 (h*t j) true := by
    simp only [Rate.weight,ite_true,abs_mul,abs_of_pos hh,one_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  exact (Rate.pay j (half_pos hd) (show 2*(δ/2)≤δ by linarith) t true).trans
    (mul_le_mul_of_nonneg_left l (norm_nonneg _))

include H hm hc hg u in
lemma finite (a : Signs n) :
    ∀ᶠ x : ℝ × ℝ in Wedge.joint, Integrable (fun t =>
      Tilt.tilt (Moment.path m c x.1) G a t * Bulk.power (Δ w) (t j) * V (x.1*x.2) (x.1*t j))
      (Window.base (Span.past x.2) n) := by
  obtain ⟨M,hM⟩ := H.bound 1 one_pos
  filter_upwards [Wedge.start,Wedge.ht.eventually (Moment.pays hm hc),
    Wedge.both.eventually hM,Wedge.both.eventually H.meas] with x hx h mh g
  let δ := Moment.path m c x.1
  have hd : 0<δ := Moment.positive_path m hc hx.1
  have f := Rate.outer_int hg u j w a hx.2 hd
  have y := Rate.outer_int hg u j w a hx.2 (half_pos hd)
  refine (y.norm.mul_const M).mono' (f.aestronglyMeasurable.mul
    (g.comp_measurable (measurable_const.mul (measurable_pi_apply j))).aestronglyMeasurable) ?_
  filter_upwards [Span.supp x.2 hx.2] with t ht
  have v := mh _ (mul_le_mul_of_nonneg_left (ht j (mem_univ _)) hx.1.le)
  have r := pay j hx.1 h.1 t hd
  simp only [Tilt.tilt,norm_mul]
  calc
    _ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight 1 (x.1*t j) true * ‖G a t‖ *
        ‖Bulk.power (Δ w) (t j)‖ * ‖V (x.1*x.2) (x.1*t j)‖ := by gcongr
    _ = ‖Tilt.switch (δ/2) t‖ * ‖G a t‖ * ‖Bulk.power (Δ w) (t j)‖ *
        (Rate.weight 1 (x.1*t j) true * ‖V (x.1*x.2) (x.1*t j)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

include H hm hc hg u in
lemma convert_row :
    ∀ᶠ x : ℝ × ℝ in Wedge.joint, Integrable (integr (Moment.path m c x.1) G j w V x) (Window.base Tilt.allTime n) ∧
      ∫ t, integr (Moment.path m c x.1) G j w V x t ∂Window.base Tilt.allTime n = row (Moment.path m c x.1) G j w V x := by
  have f := eventually_all.mpr (finite hm hc hg u j w H)
  filter_upwards [Wedge.start,f] with x hx ix
  simp only [Shore.integr,integrable_indicator_iff (measure x.2 n),IntegrableOn,integral_indicator (measure x.2 n),
    Tilt.open_at x.2 hx.2,Tilt.signed,Tilt.signedEnd,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  exact ⟨integrable_finsetSum _ (fun i _ => ix i),integral_finsetSum _ (fun i _ => ix i)⟩


end MWZ.Cross
