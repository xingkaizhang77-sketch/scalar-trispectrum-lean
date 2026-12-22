module
public import MWZ.OriginalVertex
public import Mathlib.Tactic.FinCases

/-! Common late endpoint for the separated vertex factors of section 4.
Each orientation and ordering may be treated separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Original

variable {n : ℕ}
def region (a : ℝ) (n : ℕ) := Window.base (volume.restrict (Ioo a 0)) n
def kernel (V : Fin n → Wave) (s : Set (Window.Times n)) :=
  s.indicator (fun t => ∏ i, measureVertex (V i) (t i))
def common (b : ℝ) (n : ℕ) : Set (Window.Times n) := {t | ∀ i, t i < b}
def Safe (V : Fin n → Wave) : Prop :=
  ∀ a : ℝ, a < 0 → ∀ s : Set (Window.Times n), MeasurableSet s →
    Integrable (kernel V s) (region a n) ∧
    Tendsto (fun b => ∫ t in common b n, kernel V s t ∂region a n) future
      (𝓝 (∫ t, kernel V s t ∂region a n))

theorem common_limit {a : ℝ} {f : Window.Times n → ℂ} (hf : Integrable f (region a n)) :
    Tendsto (fun b => ∫ t in common b n, f t ∂region a n) future
      (𝓝 (∫ t, f t ∂region a n)) := by
  have m (b : ℝ) : MeasurableSet (common b n) := by
    simp only [common,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  simp_rw [← integral_indicator (m _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (.of_forall fun b => (hf.indicator (m b)).aestronglyMeasurable)
    (.of_forall fun b => .of_forall fun t => ?_) hf.norm ?_
  · by_cases g : t ∈ common b n <;> simp [g]
  have H : ∀ᵐ t ∂region a n, ∀ i : Fin n, t i ∈ Ioo a 0 :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.restrict (Ioo a 0)) i).ae
        (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [H] with t ht
  have e : ∀ᶠ b in future, ∀ i, t i < b :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (ht i).2)
  exact tendsto_const_nhds.congr' (e.mono fun b hb => (indicator_of_mem hb f).symm)

theorem safe {V : Fin n → Wave} (h : ∀ i, Falls 7 (V i)) : Safe V := by
  intro a ha s hs
  have int : Integrable (kernel V s) (region a n) :=
    (Integrable.fintype_prod (μ := fun _ : Fin n => volume.restrict (Ioo a 0))
      (f := fun i => measureVertex (V i)) (fun i => (h i).integrable ha)).indicator hs
  exact ⟨int, common_limit int⟩

/-- Arbitrary finite sums of orderings, branch assignments or orientations
of a fixed arity may use the same upper cutoff. -/
theorem sum_limit {a : ℝ} (ha : a < 0) {ι : Type} (s : Finset ι)
    (V : ι → Fin n → Wave) (r : ι → Set (Window.Times n)) (z : ι → ℂ)
    (h : ∀ i ∈ s, Safe (V i)) (g : ∀ i ∈ s, MeasurableSet (r i)) :
    let f := fun t => ∑ i ∈ s, z i * kernel (V i) (r i) t
    Integrable f (region a n) ∧
    Tendsto (fun b => ∫ t in common b n, f t ∂region a n) future
      (𝓝 (∫ t, f t ∂region a n)) := by
  intro f
  have u : Integrable f (region a n) :=
    integrable_finsetSum s fun i hi => ((h i hi a ha _ (g i hi)).1).const_mul (z i)
  exact ⟨u,common_limit u⟩

/-- All three exchange topologies with arbitrary endpoint modes. Dot
products and time-independent couplings are fixed, not integrated. -/
theorem diagrams (p q r s u v c l cL cR : ℂ)
    {A B C D H J K L M N : Mode}
    (a : LightOK A) (b : LightOK B) (d : LightOK C) (e : LightOK D)
    (h : HeavyOK H) (j : HeavyOK J) (k : HeavyOK K)
    (g : HeavyOK L) (m : HeavyOK M) (f : HeavyOK N) :
    Safe ![direct p A B H,direct q C D J] ∧
    Safe ![direct p A B H,current c l q r C J K,mixing cR l s D L] ∧
    Safe ![mixing cL l p A H,current c l q r B J K,current c l s u C L M,mixing cR l v D N] ∧
    Safe ![mixing cL l p A H,neutral q B C J K,mixing cR l s D L] := by
  have R := direct_bound p a b h
  have S := direct_bound q d e j
  have T := (current_bound c l q r d j k).weaken (m := 7) (by decide)
  have F := mixing_bound cR l s e g
  have G := mixing_bound cL l p a h
  have P := (current_bound c l q r b j k).weaken (m := 7) (by decide)
  have Q := (current_bound c l s u d g m).weaken (m := 7) (by decide)
  have Y := mixing_bound cR l v e f
  have Z := (neutral_bound q b d j k).weaken (m := 7) (by decide)
  refine ⟨safe ?_, safe ?_, safe ?_, safe ?_⟩
  · intro i; fin_cases i <;> first | exact R | exact S
  · intro i; fin_cases i <;> first | exact R | exact T | exact F
  · intro i; fin_cases i <;> first | exact G | exact P | exact Q | exact Y
  · intro i; fin_cases i <;> first | exact G | exact Z | exact F

end MWZ.Original
