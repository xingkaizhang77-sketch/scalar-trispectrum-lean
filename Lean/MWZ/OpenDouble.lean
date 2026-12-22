module
public import MWZ.OpenBound
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Dominated convergence on a product of two complete past intervals, without requiring an iterated initial cutoff for the direct ordered term. -/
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

def double (W : Cutoffs) (e δ : ℝ) (F : Weight 1) (G : Weight n)
    (j : Fin n) (w v : ℝ) (a : Signs n) :=
  ∫ z, (earlier j).indicator (two e δ F G j w v a) z
    ∂(Window.base (window W) n).prod (Window.base (window W) 1)

def allTime (b δ : ℝ) (F : Weight 1) (G : Weight n)
    (j : Fin n) (w v : ℝ) (a : Signs n) :=
  ∫ z, (earlier j).indicator (two 0 δ F G j w v a) z
    ∂(Window.base (Span.past b) n).prod (Window.base (Span.past b) 1)

lemma two_open (z : Times n × Times 1) (δ : ℝ) :
    Tendsto (fun e => (earlier j).indicator (two e δ F G j w v a) z) pos0
      (𝓝 ((earlier j).indicator (two 0 δ F G j w v a) z)) := by
  by_cases h : z ∈ earlier j
  · simp only [indicator_of_mem h]
    have g : Continuous (fun e => two e δ F G j w v a z) := by
      unfold two one Tilt.tilt Tilt.switch
      fun_prop
    exact (g.tendsto _).mono_left nhdsWithin_le_nhds
  simp only [indicator_of_notMem h]
  exact tendsto_const_nhds

include fg fu hg u hδ in
theorem double_limit :
    Tendsto (fun d : ℝ × ℝ => double (Sector.clip W d.2) d.1 δ F G j w v a)
      (pos0 ×ˢ (atBot : Filter ℝ)) (𝓝 (allTime W.b δ F G j w v a)) := by
  have := Span.total W.hb
  let S := fun x => box (Sector.clip W x) n ×ˢ box (Sector.clip W x) 1
  have ms (x : ℝ) : MeasurableSet (S x) := (Span.box_ms _).prod (Span.box_ms _)
  let P := fun e => (earlier j).indicator (two e δ F G j w v a)
  let Y := fun d : ℝ × ℝ => (S d.2).indicator (P d.1)
  have r : ∀ᶠ d : ℝ × ℝ in pos0 ×ˢ (atBot : Filter ℝ), 0 < d.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  suffices Tendsto (fun d => ∫ z, Y d z ∂space W n) (pos0 ×ˢ (atBot : Filter ℝ))
      (𝓝 (allTime W.b δ F G j w v a)) by
    apply this.congr'
    filter_upwards with d
    rw [show space W n = space (Sector.clip W d.2) n from rfl]
    have := Span.total (Sector.clip W d.2).hb
    simp only [Y,integral_indicator (ms _),space,S,P,double]
    rw [← Measure.prod_restrict, Span.cut, Span.cut]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (major_int W fg fu hg u j w v a hδ).norm ?_
  · exact r.mono fun d h => (((two_int W fg fu hg u j w v a hδ h).indicator
      (earlier_ms j)).indicator (ms d.2)).aestronglyMeasurable
  · filter_upwards [r] with d hd
    filter_upwards [ordered_bound W (F:=F) (G:=G) j w v a hδ hd.le] with z hz
    exact (norm_indicator_le_norm_self _ _).trans hz
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Rate.clip_ae W),
    Measure.quasiMeasurePreserving_snd.ae (Rate.clip_ae W)] with z hx hy
  apply ((two_open (F:=F) (G:=G) j w v a z δ).comp tendsto_fst).congr'
  filter_upwards [tendsto_snd.eventually (hx.and hy)] with d hd
  exact (indicator_of_mem (show z ∈ S d.2 from hd) (P d.1)).symm

include fg hg in
lemma double_int (e δ : ℝ) :
    Integrable ((earlier j).indicator (two e δ F G j w v a))
      ((Window.base (window W) n).prod (Window.base (window W) 1)) := by
  have T (r : ℝ) {k : ℕ} : Continuous (Tilt.switch (n:=k) r) := by
    unfold Tilt.switch Tilt.length
    fun_prop
  exact ((on_box ((((T (k:=n) (e+δ)).continuousOn).mul (hg W a)).mul (power_reg W w j))).mul_prod
    (on_box (((T (k:=1) e).continuousOn.mul (fg W ![a j])).mul (power_reg W v 0)))).indicator (earlier_ms _)
end MWZ.OpenEnd
