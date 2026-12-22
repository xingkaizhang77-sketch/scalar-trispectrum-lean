module
public import MWZ.RateLedger
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Release a common lower cutoff in both integrals, keeping the same final surface on every vertex. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}

def test (o : Bool) (c : ℝ) : Set (Times 2) := {x | o = true → c < x 0}
lemma test_ms (o : Bool) (c : ℝ) : MeasurableSet (test o c) := by
  cases o <;> simp [test]; measurability
def inner (F : Times 2 → ℂ) (o : Bool) (c : ℝ) :=
  ∫ t, (test o c).indicator F t ∂base (window W) 2

lemma inner_eq (F : Times 2 → ℂ) (o : Bool) (c : ℝ) :
    inner W F o c = sliced ((box W 2).indicator F) W.b o c := by
  rw [inner,sliced,← Tilt.cut_eq,← integral_indicator (Span.box_ms _),
    ← integral_indicator (domain_ms _ _ _)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases h : t ∈ box W 2
  · have z : t ∈ domain W.b c o ↔ t ∈ test o c :=
      ⟨fun j => j.2.2,fun j => ⟨(h 0 (mem_univ _)).2,(h 1 (mem_univ _)).2,j⟩⟩
    by_cases m : t ∈ test o c
    · rw [indicator_of_mem h,indicator_of_mem m,indicator_of_mem (z.mpr m),indicator_of_mem h]
    rw [indicator_of_mem h,indicator_of_notMem m,indicator_of_notMem (mt z.mp m)]
  simp [indicator,h]

lemma clip_ae : ∀ᵐ y ∂base (Span.past W.b) n, ∀ᶠ x in atBot, y ∈ box (Sector.clip W x) n := by
  filter_upwards [Span.supp W.b W.hb] with y hy
  filter_upwards [eventually_all.mpr (fun i : Fin n => eventually_le_atBot (y i))] with x hx
  exact fun i _ => ⟨(min_le_left _ _).trans (hx i),hy i (mem_univ _)⟩

lemma inner_limit (h : Integrable F space) (o : Bool) (c : ℝ) :
    Tendsto (fun x => inner (Sector.clip W x) F o c) atBot (𝓝 (sliced F W.b o c)) := by
  simp_rw [inner_eq]
  have m (x : ℝ) := (h.indicator (Span.box_ms (Sector.clip W x))).indicator (domain_ms W.b c o)
  simp only [sliced,← integral_indicator (domain_ms _ _ _)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun x =>
    (m x).aestronglyMeasurable) ?_ h.norm ?_
  · exact .of_forall fun _ => .of_forall fun _ =>
      (norm_indicator_le_norm_self _ _).trans (norm_indicator_le_norm_self _ _)
  refine .of_forall fun y => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.mpr (fun i : Fin 2 => eventually_le_atBot (y i))] with x hx
  by_cases j : y ∈ domain W.b c o
  · have k : y ∈ box (Sector.clip W x) 2 := by
      intro i _
      refine ⟨(min_le_left _ _).trans (hx i),?_⟩
      fin_cases i
      · exact j.1
      exact j.2.1
    simp only [show (Sector.clip W x).b = W.b from rfl,indicator_of_mem j,indicator_of_mem k]
  simp only [show (Sector.clip W x).b = W.b from rfl,indicator_of_notMem j]

def boxValue (r : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (a : Signs n) (o : Bool)
    (F : Times 2 → ℂ) :=
  ∫ t, (Tilt.tilt r G a t * Bulk.power (Δ w) (t j)) * inner W F o (t j)
    ∂base (window W) n

theorem box_limit (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a))
    (hr : 0<r) (j : Fin n) (w : ℝ) (a : Signs n) (o : Bool) (h : Integrable F space) :
    Tendsto (fun x => boxValue (Sector.clip W x) r G j w a o F) atBot
      (𝓝 (remote W.b r G j w a o F)) := by
  let H := fun t : Times n => Tilt.tilt r G a t * Bulk.power (Δ w) (t j)
  let V := fun x => Sector.clip W x
  have g := outer_int hg u j w a W.hb hr
  let μ := base (Span.past W.b) n
  let B := fun x => (box (V x) n).indicator (fun t => H t * inner (V x) F o (t j))
  have m (x : ℝ) : Integrable (B x) μ := by
    simp only [B,inner_eq]
    exact (remote_int hg u j w a W.hb hr o (h.indicator (Span.box_ms (V x)))).indicator
      (Span.box_ms (V x))
  suffices Tendsto (fun x => ∫ t, B x t ∂μ) atBot (𝓝 (remote W.b r G j w a o F)) by
    apply this.congr' (.of_forall fun x => ?_)
    rw [show μ = base (Span.past (V x).b) n from rfl]
    unfold B
    rw [integral_indicator (Span.box_ms _),Span.cut]
    rfl
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun x =>
    (m x).aestronglyMeasurable) ?_ (g.norm.mul_const (∫ t, ‖F t‖ ∂space)) ?_
  · refine .of_forall fun x => .of_forall fun t => ?_
    apply (norm_indicator_le_norm_self _ _).trans
    rw [norm_mul,inner_eq,sliced,← integral_indicator (domain_ms _ _ _)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le h.norm (.of_forall fun _ =>
      (norm_indicator_le_norm_self _ _).trans (norm_indicator_le_norm_self _ _))) (norm_nonneg _)
  filter_upwards [clip_ae W] with t ht
  apply ((inner_limit W h o (t j)).const_mul (H t)).congr'
  filter_upwards [ht] with x hx
  exact (indicator_of_mem hx (fun y => H y * inner (V x) F o (y j))).symm
end MWZ.Rate
