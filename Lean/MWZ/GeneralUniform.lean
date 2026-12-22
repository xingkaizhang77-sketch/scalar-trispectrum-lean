module
public import MWZ.GeneralCluster
public import MWZ.GeneralRecovery

/-! Uniform over any prescribed compact hard band, even when the
limiting hard energies do not exist. A bad sequence can be completed
to a conserving path without imposing a direction at zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)


def means (K : Mom) : ℝ × ℝ :=
  ((mag (K 0)+mag (K 1))/2,(mag (K 2)+mag (K 3))/2)

def admissible (d D s : ℝ) (K : Mom) : Prop :=
  means K ∈ Icc d D ×ˢ Icc d D ∧ K 0+K 1+(K 2+K 3)=0 ∧ mag (K 0+K 1)=s

variable {d D k l : ℝ}
lemma constant_mean (hk : 0<k) (hl : 0<l) :
    ∀ᶠ q in pos0, means (Probe.Geometry.quad k l q) = (k,l) := by
  filter_upwards [Ioc_mem_nhdsGT (lt_min hk hl)] with q hq
  obtain ⟨a,b,c,f⟩ := Probe.Geometry.lengths hk hl (Ioc_subset_Icc_self hq)
  simp only [means,Probe.Geometry.quad,Link.mom,a,b,c,f]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem transfer_all (hd : 0<d) {F : ℝ → Mom → Prop}
    (paths : ∀ k l X, 0<k → 0<l → Path k l X → ∀ᶠ s in pos0, F s (X s)) :
    ∀ᶠ s in pos0, ∀ K, admissible d D s K → F s K := by
  classical
  by_contra bad
  have n : (pos0 ⊓ 𝓟 {s | ¬∀ K, admissible d D s K → F s K}).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp bad)
  obtain ⟨u,hu⟩ := exists_seq_tendsto (pos0 ⊓ 𝓟 {s | ¬∀ K, admissible d D s K → F s K})
  obtain ⟨t,v⟩ := tendsto_inf.1 hu
  have fail : ∀ᶠ n in atTop, ∃ K, admissible d D (u n) K ∧ ¬F (u n) K := by
    filter_upwards [tendsto_principal.1 v] with n hn
    change ¬∀ K, admissible d D (u n) K → F (u n) K at hn
    push Not at hn
    exact hn
  let X (s : ℝ) := if h : ∃ K, admissible d D s K ∧ ¬F s K then h.choose else (0:Mom)
  have x : ∀ᶠ n in atTop, admissible d D (u n) (X (u n)) ∧ ¬F (u n) (X (u n)) := by
    filter_upwards [fail] with n hn
    rw [show X (u n) = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨⟨k,l⟩,lim,φ,m,a⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' (x := fun i => means (X (u i)))
      (x.mono (fun _ b => b.1.1)).frequently
  have hk : 0<k := hd.trans_le lim.1.1
  have hl : 0<l := hd.trans_le lim.2.1
  let Y (s : ℝ) := if h : ∃ K, admissible d D s K ∧ ¬F s K then h.choose else Probe.Geometry.quad k l s
  have y : ∀ᶠ n in atTop, admissible d D (u n) (Y (u n)) ∧ ¬F (u n) (Y (u n)) ∧
      means (Y (u n)) = means (X (u n)) := by
    filter_upwards [fail] with n hn
    simp only [Y,X,dite_eq_left hn]
    exact ⟨hn.choose_spec.1,hn.choose_spec.2,trivial⟩
  have z := m.tendsto_atTop.eventually y
  have b : Tendsto ((means ∘ Y) ∘ (u ∘ φ)) atTop (𝓝 (k,l)) :=
    a.congr' (z.mono fun _ j => j.2.2.symm)
  let Z (s : ℝ) := if s ∈ range (u ∘ φ) then Y s else Probe.Geometry.quad k l s
  have cont : Tendsto (means ∘ Z) pos0 (𝓝 (k,l)) := by
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    obtain ⟨N,w⟩ := eventually_atTop.1 (b.eventually hS)
    have avoid : ∀ᶠ q in pos0, ∀ n ∈ Iio N, q ≠ (u ∘ φ) n := by
      apply (eventually_all_finite (finite_Iio N)).mpr
      intro n _
      by_cases e : 0<(u ∘ φ) n
      · filter_upwards [Ioo_mem_nhdsGT e] with q hq using hq.2.ne
      · filter_upwards [self_mem_nhdsWithin] with q hq using ((not_lt.mp e).trans_lt (mem_Ioi.mp hq)).ne'
    filter_upwards [avoid,constant_mean hk hl] with q r j
    simp only [Function.comp_apply,Z]
    split
    next h =>
      obtain ⟨n,rfl⟩ := h
      exact w n (le_of_not_gt fun hn => r n hn rfl)
    next => rw [j]; exact mem_of_mem_nhds hS
  rw [nhds_prod_eq] at cont
  have path : Path k l Z := by
    refine ⟨?_,?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have base : Probe.Geometry.quad k l s 0 + Probe.Geometry.quad k l s 1 + (Probe.Geometry.quad k l s 2 + Probe.Geometry.quad k l s 3) = 0 ∧
          mag (Probe.Geometry.quad k l s 0+Probe.Geometry.quad k l s 1) = s := by
        rw [← add_assoc]
        exact ⟨Probe.Geometry.total k l s,(Probe.Geometry.pair k l hs).1⟩
      unfold Z Y
      split
      · split
        next h => exact h.choose_spec.1.2
        exact base
      exact base
    · simpa only [Function.comp_apply,means,add_halves] using
        (cont.fst.add cont.fst)
    · simpa only [Function.comp_apply,means,add_halves] using
        (cont.snd.add cont.snd)
  obtain ⟨n,e,j⟩ := (z.and ((t.comp m.tendsto_atTop).eventually (paths k l Z hk hl path))).exists
  rw [show Z ((u ∘ φ) n) = Y ((u ∘ φ) n) from ite_eq_left (mem_range_self n)] at j
  exact e.2.1 j

def Uniform (p : Model) := ∀ d D : ℝ, 0<d → ∀ ε : ℝ, 0<ε → ∀ᶠ s in pos0,
  ∀ K, admissible d D s K → Fixed p K s ∧ Recovery p K s ∧ ‖read p K s - actual p K s‖ < ε

theorem uniform {p : Model} {g : Action.Grad} {pot f v : Wave}
    (h : EOM p g pot f v) (bg : f 0 = p.BG) (ha : p.α≠0) (hl : 0<p.l) : Uniform p := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro d D hd ε he
  refine transfer_all hd ?_
  intro k l X hk ht path
  have t := result h bg hp ha hk ht (ExchangeDiff.orderedEnds p hk ht ha hl) path
  filter_upwards [t.orderedEnds,recovery hk ht path t,Metric.tendsto_nhds.mp t.varying ε he] with s a b c
  exact ⟨a,b,by simpa only [dist_zero_right] using c⟩

end MWZ.General
