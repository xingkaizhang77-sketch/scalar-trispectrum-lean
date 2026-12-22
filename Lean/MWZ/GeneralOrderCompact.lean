module
public import MWZ.GeneralOrderEdge
public import MWZ.PhaseRHS

/-! A finite window admits direct domination. Each weight converges along
the path, with no condition on the hard-leg unit vectors. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving


open MWZ.Spectrum
structure Vary {α : Type} [TopologicalSpace α] (s : Set α) (f : ℝ → α → ℂ) (g : α → ℂ) : Prop where
  pt : ∀ t ∈ s, Tendsto (fun q => f q t) pos0 (𝓝 (g t))
  bound : ∃ C : ℝ, 0≤C ∧ ∀ᶠ q in pos0, ∀ t ∈ s, ‖f q t‖ ≤ C
  reg : ∀ᶠ q in pos0, ContinuousOn (f q) s

namespace Vary
variable {α : Type} [TopologicalSpace α] {s : Set α} {f h : ℝ → α → ℂ} {g k : α → ℂ}

theorem mul (a : Vary s f g) (b : Vary s h k) :
    Vary s (fun q t => f q t * h q t) (fun t => g t * k t) := by
  refine ⟨fun t ht => (a.pt t ht).mul (b.pt t ht),?_,?_⟩
  · obtain ⟨A,ap,au⟩ := a.bound
    obtain ⟨B,bp,bu⟩ := b.bound
    refine ⟨A*B,mul_nonneg ap bp,?_⟩
    filter_upwards [au,bu] with q l r t ht
    rw [norm_mul]
    exact mul_le_mul (l t ht) (r t ht) (norm_nonneg _) ap
  · filter_upwards [a.reg,b.reg] with q u v
    exact u.mul v

theorem const (hs : IsCompact s) (hg : ContinuousOn g s) : Vary s (fun _ => g) g := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg
  exact ⟨fun _ _ => tendsto_const_nhds, ⟨max 0 C,le_max_left _ _,.of_forall
    fun _ t ht => (hC t ht).trans (le_max_right _ _)⟩,.of_forall fun _ => hg⟩

theorem scalar {u : ℝ → ℂ} {z : ℂ} (hu : Tendsto u pos0 (𝓝 z)) :
    Vary s (fun q _ => u q) (fun _ => z) :=
  ⟨fun _ _ => hu,⟨‖z‖+1,by positivity,
    (hu.norm.eventually (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))).mono
    fun _ h _ _ => le_of_lt h⟩,.of_forall fun _ => continuousOn_const⟩

theorem compact (hs : IsCompact s) {R : ℝ} {u : ℝ → ℝ} (hR : 0<R) (hu : Tendsto u pos0 (𝓝 R))
    (F : ℝ → α → ℂ) (hF : ContinuousOn (fun z : ℝ × α => F z.1 z.2) (Ioi 0 ×ˢ s)) :
    Vary s (fun q => F (u q)) (F R) := by
  have P := hu.eventually (lt_mem_nhds hR)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine (hF (R,t) ⟨hR,ht⟩).tendsto.comp (show Tendsto (fun q => (u q,t)) pos0 _ from ?_)
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.prodMk_nhds tendsto_const_nhds,P.mono fun _ p => ⟨p,ht⟩⟩
  · have h : Icc (R/2) (2*R) ×ˢ s ⊆ Ioi (0:ℝ) ×ˢ s :=
      fun _ hz => ⟨lt_of_lt_of_le (half_pos hR) hz.1.1,hz.2⟩
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn (hF.mono h)
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    filter_upwards [hu.eventually (Icc_mem_nhds (half_lt_self hR)
      (show R<2*R by linarith))] with q uq t ht
    exact (hC (u q,t) ⟨uq,ht⟩).trans (le_max_right _ _)
  · filter_upwards [P] with q pq
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨pq,ht⟩

theorem pull {β : Type} [TopologicalSpace β] {r : Set β} (a : Vary s f g)
    {j : β → α} (hi : Continuous j) (hj : MapsTo j r s) :
    Vary r (fun q t => f q (j t)) (fun t => g (j t)) := by
  obtain ⟨C,p,c⟩ := a.bound
  exact ⟨fun t ht => a.pt _ (hj ht),⟨C,p,c.mono fun _ u _ ht => u _ (hj ht)⟩,
    a.reg.mono fun _ u => u.comp hi.continuousOn hj⟩

variable {w : Cutoffs} {n : ℕ}
theorem skInt {F : ℝ → Times n → ℂ} {G : Times n → ℂ} (a : Vary (box w n) F G) :
    Tendsto (fun q => ∫ t, F q t ∂base (window w) n) pos0 (𝓝 (∫ t, G t ∂base (window w) n)) := by
  obtain ⟨C,_,c⟩ := a.bound
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (a.reg.mono fun _ h => (on_box h).aestronglyMeasurable)
    (c.mono fun _ h => (box_mem w).mono fun t ht => h t ht) (integrable_const _)
    ((box_mem w).mono fun t ht => a.pt t ht)

theorem int {F : ℝ → Wave} {G : Wave} (a : Vary (Icc w.a w.b) F G) (hw : w.a≤w.b) :
    Tendsto (fun q => ∫ t in w.a..w.b, F q t) pos0 (𝓝 (∫ t in w.a..w.b, G t)) := by
  simp only [intervalIntegral.integral_of_le hw]
  obtain ⟨C,_,c⟩ := a.bound
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (a.reg.mono fun _ h => (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (c.mono fun _ h => (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      h t (Ioc_subset_Icc_self ht)) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => a.pt t (Ioc_subset_Icc_self ht))
end Vary

lemma compact_box (w : Cutoffs) (n : ℕ) : IsCompact (box w n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

end MWZ.GeneralOrder
