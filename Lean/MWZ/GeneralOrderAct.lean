module
public import MWZ.GeneralOrderCompact
import all Clock.BDModeWindow
/-! Passing a hard endpoint through the strictly ordered central response. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum


namespace Vary
variable {α : Type} [TopologicalSpace α] {S : Set α} {f g : ℝ → α → ℂ} {F G : α → ℂ}

theorem add (a : Vary S f F) (b : Vary S g G) :
    Vary S (fun s t => f s t + g s t) (fun t => F t + G t) := by
  obtain ⟨A,ha,au⟩ := a.bound
  obtain ⟨B,hb,bu⟩ := b.bound
  refine ⟨fun t ht => (a.pt t ht).add (b.pt t ht),⟨A+B,add_nonneg ha hb,?_⟩,?_⟩
  · filter_upwards [au,bu] with s i j t ht
    exact (norm_add_le _ _).trans (add_le_add (i t ht) (j t ht))
  · filter_upwards [a.reg,b.reg] with s i j
    exact i.add j

theorem sum {β : Type} [Fintype β] {L : ℝ → β → α → ℂ} {R : β → α → ℂ}
    (h : ∀ b, Vary S (fun q => L q b) (R b)) :
    Vary S (fun q t => ∑ b, L q b t) (fun t => ∑ b, R b t) := by
  classical
  induction (Finset.univ : Finset β) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact scalar tendsto_const_nhds
  | @insert i u hu ih =>
      simp only [Finset.sum_insert hu]
      exact (h i).add ih

variable {w : Cutoffs} {n : ℕ}
theorem pair {U : ℝ → Times n → ℂ} {Z : Times n → ℂ}
    {K : ℝ → Times n → ℂ} (h : Vary (box w n) U Z)
    (hk : ContinuousOn (fun z : ℝ × Times n => K z.1 z.2) (Icc w.a w.b ×ˢ box w n)) :
    Vary (Icc w.a w.b)
      (fun q t => ∫ x, U q x * K t x ∂base (window w) n)
      (fun t => ∫ x, Z x * K t x ∂base (window w) n) := by
  obtain ⟨A,ap,au⟩ := h.bound
  obtain ⟨B,bu⟩ := (isCompact_Icc.prod (compact_box w n)).exists_bound_of_continuousOn hk
  have k (t : ℝ) (ht : t ∈ Icc w.a w.b) : ContinuousOn (K t) (box w n) :=
    hk.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩)
  have cover (q : ℝ) (u : ∀ x ∈ box w n, ‖U q x‖ ≤ A) (t : ℝ) (ht : t ∈ Icc w.a w.b) :
      ∀ᵐ x ∂base (window w) n, ‖U q x * K t x‖ ≤ A*B := by
    filter_upwards [box_mem w] with x hx
    rw [norm_mul]
    exact mul_le_mul (u x hx) (bu (t,x) ⟨ht,hx⟩) (norm_nonneg _) ap
  refine ⟨fun t ht => (h.mul (const (compact_box w n) (k t ht))).skInt,?_,?_⟩
  · let C := ∫ _ : Times n, A*B ∂base (window w) n
    refine ⟨max 0 C, le_max_left _ _,?_⟩
    filter_upwards [au] with q u t ht
    exact (norm_integral_le_of_norm_le (integrable_const (A*B)) (cover q u t ht)).trans
      (le_max_right _ _)
  · filter_upwards [au,h.reg] with q u r
    apply continuousOn_of_dominated (bound := fun _ => A*B)
    · exact fun t ht => (on_box (r.mul (k t ht))).aestronglyMeasurable
    · exact cover q u
    · exact integrable_const _
    · filter_upwards [box_mem w] with x hx
      exact continuousOn_const.mul
        (hk.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h => ⟨h,hx⟩)

end Vary

variable (w : Cutoffs) (p : Model) {n : ℕ}

lemma kernel_cont (i : Fin n) (a b : Bool) :
    ContinuousOn (fun z : ℝ × Times n => Order.kernel p.m a (z.2 i) b z.1)
      (Icc w.a w.b ×ˢ box w n) := by
  have r := BD.Schlafli.approx_cont p.m one_pos
  let S := Icc w.a w.b ×ˢ box w n
  have cf : ContinuousOn (fun z : ℝ × Times n => BD.Schlafli.approxMode 1 p.m z.1) S :=
    r.comp continuous_fst.continuousOn fun _ h => h.1.2.trans_lt w.hb
  have t : Continuous (fun z : ℝ × Times n => z.2 i) := (continuous_apply i).comp continuous_snd
  have cg : ContinuousOn (fun z : ℝ × Times n => BD.Schlafli.approxMode 1 p.m (z.2 i)) S :=
    r.comp t.continuousOn fun _ h => (h.2 i (mem_univ _)).2.trans_lt w.hb
  by_cases e : a = b
  · simp only [Order.kernel,e,true_and]
    apply ContinuousOn.if _ ((continuousOn_const.mul ((cg.mul cf.star).sub
      (cg.star.mul cf))).mono inter_subset_left) continuousOn_const
    intro z hz
    have eq : z.1=z.2 i := frontier_lt_subset_eq continuous_fst t hz.2
    simp [eq,mul_comm]
  · simp only [Order.kernel,e,false_and,ite_false]
    exact continuousOn_const

lemma varying_act {L : ℝ → Weight n} {R : Weight n} (i : Fin n) (b : Bool)
    (h : ∀ a, Vary (box w n) (fun s => L s a) (R a)) :
    Vary (Icc w.a w.b) (fun s => act w p.m (L s) i b) (act w p.m R i b) := by
  unfold act
  apply Vary.sum
  intro a
  exact (h a).pair (kernel_cont w p i (a i) b)

end MWZ.GeneralOrder
