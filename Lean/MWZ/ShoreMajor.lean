module
public import MWZ.ShoreWing
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A common majorant after grouping the later signs, uniform in both scales. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable {n : ℕ} {δ : ℝ} (hd : 0<δ) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (w : ℝ) {V : ℝ → Wave} (H : Ready V)

def row (δ : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (V : ℝ → Wave) (x : ℝ × ℝ) :=
  ∑ a, OpenEnd.final x.2 δ G j w a (fun t => V (x.1*x.2) (x.1*t))

def integr (δ : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (V : ℝ → Wave) (x : ℝ × ℝ) :=
  (Span.region x.2 n).indicator fun t => Tilt.signed δ w G j t * V (x.1*x.2) (x.1*t j)

lemma measure (b : ℝ) (n : ℕ) : MeasurableSet (Span.region b n) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Iic

lemma weight_rate {h : ℝ} (hh : 0<h) (h1 : h≤1) (t : Times n) (hd : 0<δ) :
    ‖Tilt.switch δ t‖ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight (δ/2) (h*t j) true :=
  (Rate.pay j (half_pos hd) (show 2*(δ/2)≤δ by linarith) t true).trans
    (mul_le_mul_of_nonneg_left (Tie.weight_scaled (half_pos hd) hh h1 (t j)) (norm_nonneg _))

include H hd hg u in
lemma finite (a : Signs n) :
    ∀ᶠ x : ℝ × ℝ in Wedge.joint, Integrable (fun t =>
      Tilt.tilt δ G a t * Bulk.power (Δ w) (t j) * V (x.1*x.2) (x.1*t j))
      (Window.base (Span.past x.2) n) := by
  obtain ⟨M,hM⟩ := H.bound _ (half_pos hd)
  filter_upwards [Wedge.start,Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos),
    Wedge.both.eventually hM,Wedge.both.eventually H.meas] with x hx h m g
  have f := Rate.outer_int hg u j w a hx.2 hd
  have y := Rate.outer_int hg u j w a hx.2 (half_pos hd)
  refine (y.norm.mul_const M).mono' (f.aestronglyMeasurable.mul
    (g.comp_measurable (measurable_const.mul (measurable_pi_apply j))).aestronglyMeasurable) ?_
  filter_upwards [Span.supp x.2 hx.2] with t ht
  have v := m _ (mul_le_mul_of_nonneg_left (ht j (mem_univ _)) hx.1.le)
  have r := weight_rate j hx.1 h.2.le t hd
  simp only [Tilt.tilt,norm_mul]
  calc
    _ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight (δ/2) (x.1*t j) true * ‖G a t‖ *
        ‖Bulk.power (Δ w) (t j)‖ * ‖V (x.1*x.2) (x.1*t j)‖ := by gcongr
    _ = ‖Tilt.switch (δ/2) t‖ * ‖G a t‖ * ‖Bulk.power (Δ w) (t j)‖ *
        (Rate.weight (δ/2) (x.1*t j) true * ‖V (x.1*x.2) (x.1*t j)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

include H hd hg u in
lemma convert_row :
    ∀ᶠ x in Wedge.joint, Integrable (integr δ G j w V x) (Window.base Tilt.allTime n) ∧
      ∫ t, integr δ G j w V x t ∂Window.base Tilt.allTime n = row δ G j w V x := by
  have f := eventually_all.mpr (finite hd hg u j w H)
  filter_upwards [Wedge.start,f] with x hx ix
  simp only [integr,integrable_indicator_iff (measure x.2 n),IntegrableOn,integral_indicator (measure x.2 n),
    Tilt.open_at x.2 hx.2,Tilt.signed,Tilt.signedEnd,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  exact ⟨integrable_finsetSum _ (fun i _ => ix i),integral_finsetSum _ (fun i _ => ix i)⟩

include H hd in
lemma major :
    ∃ M : ℝ, ∀ᶠ x in Wedge.joint, ∀ᵐ t ∂Window.base Tilt.allTime n,
      ‖integr δ G j w V x t‖ ≤ ‖Tilt.signed (δ/2) 0 G j t‖ * M := by
  obtain ⟨M,hM⟩ := H.bound _ (half_pos hd)
  refine ⟨|M|,?_⟩
  filter_upwards [Wedge.start,Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos),Wedge.both.eventually hM]
    with x hx h m
  filter_upwards [Tilt.support n] with t ht
  by_cases r : t ∈ Span.region x.2 n
  · have v := (m _ (mul_le_mul_of_nonneg_left (r j (mem_univ _)) hx.1.le)).trans (le_abs_self M)
    have g := weight_rate j hx.1 h.2.le t hd
    have a : ‖Tilt.signedEnd w G j t‖ = ‖Tilt.signedEnd 0 G j t‖ := by
      simp only [Tilt.signedEnd,← Finset.sum_mul,norm_mul,Bulk.power,
        norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (ht j))]
      simp [Δ,ix]
    rw [integr,indicator_of_mem r,Tilt.signed,Tilt.signed,norm_mul,norm_mul,norm_mul,a]
    calc
      _ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight (δ/2) (x.1*t j) true * ‖Tilt.signedEnd 0 G j t‖ *
         ‖V (x.1*x.2) (x.1*t j)‖ := by gcongr
      _ = ‖Tilt.switch (δ/2) t‖ * ‖Tilt.signedEnd 0 G j t‖ *
        (Rate.weight (δ/2) (x.1*t j) true * ‖V (x.1*x.2) (x.1*t j)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)
  rw [integr,indicator_of_notMem r,norm_zero];positivity
end MWZ.Shore
