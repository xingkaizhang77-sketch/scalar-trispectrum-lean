module
public import MWZ.OpenSum
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! In the ordered sector the later end pays for the past growth of the direct current, even after the common switch has been removed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {F : Weight 1}
  (fg : ∀ X, Order.acceptable X F) (fu : ∀ a, Uniform (F a))
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w v : ℝ)
  (a : Signs n) {δ : ℝ} (hδ : 0<δ)

abbrev space (W : Cutoffs) (n : ℕ) :=
  (Window.base (Span.past W.b) n).prod (Window.base (Span.past W.b) 1)

def earlier (j : Fin n) := {z : Times n × Times 1 | z.1 j < z.2 0}

lemma earlier_ms : MeasurableSet (earlier j) := by
  unfold earlier
  exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_snd)

def one (e : ℝ) (F : Weight 1) (v : ℝ) (a : Bool) (x : Times 1) :=
  Tilt.tilt e F ![a] x * Bulk.power (Δ v) (x 0)

def two (e δ : ℝ) (F : Weight 1) (G : Weight n) (j : Fin n) (w v : ℝ) (a : Signs n)
    (z : Times n × Times 1) :=
  (Tilt.tilt (e+δ) G a z.1 * Bulk.power (Δ w) (z.1 j)) * one e F v (a j) z.2

def major (δ : ℝ) (F : Weight 1) (G : Weight n) (j : Fin n) (w v : ℝ) (a : Signs n)
    (z : Times n × Times 1) :=
  (Tilt.tilt (δ/2) G a z.1 * Bulk.power (Δ w) (z.1 j)) * one (δ/2) F v (a j) z.2

include hδ in
lemma ordered_bound {e : ℝ} (he : 0≤e) :
    ∀ᵐ z ∂space W n, ‖(earlier j).indicator (two e δ F G j w v a) z‖ ≤ ‖major δ F G j w v a z‖ := by
  have := Span.total W.hb
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Span.supp W.b W.hb)] with z hz
  by_cases h : z ∈ earlier j
  · have x : z.2 0 < 0 := (hz 0 (mem_univ _)).trans_lt W.hb
    have y : z.1 j < z.2 0 := h
    have h₁ : ‖Tilt.switch (e+δ) z.1‖ * ‖Tilt.switch e z.2‖ ≤
        ‖Tilt.switch (δ/2) z.1‖ * ‖Tilt.switch (δ/2) z.2‖ := by
      have k := Rate.pay j (half_pos hδ) (show 2*(δ/2) ≤ e+δ by linarith) z.1 true
      apply (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [Rate.weight,Tilt.switch,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
      simp [Tilt.length,
        abs_of_neg x,abs_of_neg (y.trans x)]
      nlinarith
    rw [indicator_of_mem h]
    simp only [two,major,one,Tilt.tilt,norm_mul]
    convert mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ‖G a z.1‖ * ‖Bulk.power (Δ w) (z.1 j)‖ *
      ‖F ![a j] z.2‖ * ‖Bulk.power (Δ v) (z.2 0)‖ by positivity) using 1 <;> ring
  rw [indicator_of_notMem h,norm_zero]
  exact norm_nonneg _

include fg fu hg u hδ in
lemma major_int : Integrable (major δ F G j w v a) (space W n) := by
  have := Span.total W.hb
  exact (Rate.outer_int hg u j w a W.hb (half_pos hδ)).mul_prod
    (Rate.outer_int fg fu 0 v ![a j] W.hb (half_pos hδ))

include fg fu hg u hδ in
lemma two_int {e : ℝ} (he : 0<e) : Integrable (two e δ F G j w v a) (space W n) := by
  have := Span.total W.hb
  exact (Rate.outer_int hg u j w a W.hb (add_pos he hδ)).mul_prod
    (Rate.outer_int fg fu 0 v ![a j] W.hb he)
end MWZ.OpenEnd
