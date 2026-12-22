module
public import MWZ.GeneralBridge

/-! Compactness transfers statements about the actual momentum q from
converging vector representatives to paths with only limiting lengths.
The interpolated path need not be continuous away from q = 0. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

open MWZ.ExchangeBox MWZ.Triad Clock.Paper

lemma patch {α : Type} [TopologicalSpace α] {T X : ℝ → α} {K : α} {u : ℕ → ℝ}
    (lim : Tendsto (X ∘ u) atTop (𝓝 K)) (fill : Tendsto T pos0 (𝓝 K)) :
    ∃ Y : ℝ → α, Tendsto Y pos0 (𝓝 K) ∧ (∀ n, Y (u n) = X (u n)) ∧
      ∀ q, Y q = X q ∨ Y q = T q := by
  classical
  let Y := fun q => if q ∈ Set.range u then X q else T q
  refine ⟨Y,?_,fun n => ite_eq_left (mem_range_self n),fun q => ?_⟩
  · apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    obtain ⟨N,z⟩ := eventually_atTop.1 (lim.eventually hS)
    have avoid : ∀ᶠ q in pos0, ∀ n ∈ Iio N, q ≠ u n := by
      apply (eventually_all_finite (finite_Iio N)).mpr
      intro n _
      by_cases a : 0<u n
      · filter_upwards [Ioo_mem_nhdsGT a] with q hq using hq.2.ne
      · filter_upwards [self_mem_nhdsWithin] with q hq using ((not_lt.mp a).trans_lt (mem_Ioi.mp hq)).ne'
    filter_upwards [avoid,fill.eventually hS] with q a b
    by_cases e : q ∈ Set.range u
    · rw [show Y q = X q from ite_eq_left e]
      obtain ⟨n,rfl⟩ := e
      exact z n (le_of_not_gt fun hn => a n hn rfl)
    · exact (show Y q = T q from ite_eq_right e).symm ▸ b
  · unfold Y; split <;> simp

theorem compact_transfer {Z : ℝ → Mom} (D : Central.Data)
    (c : ∀ᶠ q in pos0, Z q 0 + Z q 1 + Z q 2 + ray q = 0)
    (b : ∀ q n, 3 ≤ n → Z q n = 0)
    (h₀ : Tendsto (fun q => mag (Z q 0)) pos0 (𝓝 (D.y/ExchangeSingle.total D)))
    (h₁ : Tendsto (fun q => mag (Z q 1)) pos0 (𝓝 (D.z/ExchangeSingle.total D)))
    (h₂ : Tendsto (fun q => mag (Z q 2)) pos0 (𝓝 (D.x/ExchangeSingle.total D)))
    {F : (ℝ → Mom) → ℝ → Prop}
    (atPoint : ∀ X Y q, X q=Y q → F X q → F Y q)
    (good : ∀ K Y, Central.route D K → PhysicalPath Y K → ∀ᶠ q in pos0, F Y q) :
    ∀ᶠ q in pos0, F Z q := by
  by_contra bad
  have n : (pos0 ⊓ 𝓟 {q | ¬F Z q}).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp bad)
  obtain ⟨u,hu⟩ := exists_seq_tendsto (pos0 ⊓ 𝓟 {q | ¬F Z q})
  obtain ⟨t,v⟩ := tendsto_inf.1 hu
  have fail : ∀ᶠ n in atTop, ¬F Z (u n) := tendsto_principal.1 v
  obtain ⟨rx,ry,rz,_⟩ := hard_ratios D.hx D.hy D.hz
  have bound : ∀ᶠ q in pos0, ∀ a, Z q a ∈ Metric.closedBall (0:Vec) 1 := by
    filter_upwards [h₀.eventually (gt_mem_nhds (show D.y/ExchangeSingle.total D < 1 by unfold ExchangeSingle.total;linarith [D.ay])),
      h₁.eventually (gt_mem_nhds (show D.z/ExchangeSingle.total D < 1 by unfold ExchangeSingle.total;linarith [D.az])),
      h₂.eventually (gt_mem_nhds (show D.x/ExchangeSingle.total D < 1 by unfold ExchangeSingle.total;linarith [D.ax]))]
      with q A B C a
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases d : 3≤a
    · simp [b _ _ d]
    have g : mag (Z q a) ≤ 1 := by
      change mag (Z q 0) < 1 at A
      change mag (Z q 1) < 1 at B
      change mag (Z q 2) < 1 at C
      interval_cases a
      · exact A.le
      · exact B.le
      · exact C.le
    apply le_trans _ g
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,sq]
    exact Finset.single_le_sum (f:=fun a' => Z q a a' * Z q a a')
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  obtain ⟨K,_,φ,m,lim⟩ := (isCompact_pi_infinite (fun _ : ℕ => isCompact_closedBall (0:Vec) 1)).tendsto_subseq'
    (x:=Z ∘ u) (t.eventually bound).frequently
  have t' := t.comp m.tendsto_atTop
  obtain ⟨l,r⟩ := show Tendsto (Z ∘ (u ∘ φ)) atTop (𝓝 K) ∧
      (∀ᶠ n in atTop, ¬F Z ((u ∘ φ) n)) from ⟨lim,m.tendsto_atTop.eventually fail⟩
  have g := tendsto_pi_nhds.mp l
  have z : K 0 + K 1 + K 2 + 0 = 0 := tendsto_nhds_unique
    ((((g 0).add (g 1)).add (g 2)).add (ray_limit.comp t'))
    (tendsto_const_nhds.congr' ((t'.eventually c).mono fun _ a => a.symm))
  rw [add_zero] at z
  have k : Central.route D K := ⟨Attach.closed rx ry rz
    (tendsto_nhds_unique (vector_cont.continuousAt.tendsto.comp (g 2)) (h₂.comp t'))
    (tendsto_nhds_unique (vector_cont.continuousAt.tendsto.comp (g 0)) (h₀.comp t'))
    (tendsto_nhds_unique (vector_cont.continuousAt.tendsto.comp (g 1)) (h₁.comp t')) z,z⟩
  have e := exists_path z
  obtain ⟨Y,L,a,y⟩ := patch l e.1
  have phys : PhysicalPath Y K := by
    refine ⟨L,?_⟩
    filter_upwards [c,e.2] with q p t
    rcases y q with j|j <;> rw [j] <;> assumption
  obtain ⟨n,i,j⟩ := (r.and (t'.eventually (good K Y k phys))).exists
  exact i (atPoint _ _ _ (a n) j)
end MWZ.General
