module
public import MWZ.JoinAverage
/-! A single raw integral, from the fixed-window action to the
coefficient recovered by measurements of its ratio dependence.
The endpoint order is part of the definition of read. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
open Clock.Paper

lemma unique {f : Reg} {x y : ℂ} (hx : Evaluates f x) (hy : Evaluates f y) : x=y := by
  obtain ⟨L,A,B⟩ := hx
  obtain ⟨M,C,D⟩ := hy
  apply tendsto_nhds_unique B
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact tendsto_nhds_unique (C t ht) (A t ht)

include H in
theorem check (hl : 0<p.l) (ha : p.α≠0) (hh : 0<h)
    (hr : mag (sortedMom (X 0) 1) ≤ mag (sortedMom (X 0) 3)/h) :
    let K := sortedMom (X 0)
    Evaluates (read p K h) (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) -
      (h:ℂ)^(9/2:ℂ) * released p K h) := by
  intro K
  rw [← compare p K (Trace.pos H 1) (Trace.pos H 3) ha hh hr]
  exact waveform p H hl h

include H in
theorem discrepancy (hl : 0<p.l) (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1)
    (f : ℝ → ℂ) (hf : ∀ᶠ h in pos0, Evaluates (read p (sortedMom (X 0)) h) (f h)) (z : ℂ) :
    let K := sortedMom (X 0)
    ¬ Tendsto (fun h : ℝ => (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) - f h) /
      (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 z) := by
  intro K t
  have a := Trace.pos H 1
  apply Spectrum.distinct p K a (Trace.pos H 3) hl ha hc hn z
  apply t.congr'
  filter_upwards [hf,Ioo_mem_nhdsGT (div_pos (Trace.pos H 3) a)] with x g b
  have m : mag (K 1) ≤ mag (K 3)/x := by
    rw [le_div_iff₀ b.1,mul_comm];exact ((lt_div_iff₀ a).mp b.2).le
  have v := unique g (check p H hl ha b.1 m)
  rw [v,sub_sub_cancel,mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr b.1.ne')))]

include H in
theorem special (hl : 0<p.l) (ha : p.α≠0) (hc : p.c=1) (hh : 0<h)
    (hr : mag (sortedMom (X 0) 1) ≤ mag (sortedMom (X 0) 3)/h) :
    let K := sortedMom (X 0)
    Evaluates (read p K h) (Local.printedLocal p (mag (K 1)) (mag (K 3)/h)) := by
  intro K
  have v := check p H hl ha hh hr
  dsimp only at v
  rw [← exact_scale p _ (Trace.pos H 1) (Trace.pos H 3) hh,
      Trace.zero p (Span.change (sortedMom (X 0)) h) (Trace.pos H 1) (Mean.pos hh (Trace.pos H 3)) hc,sub_zero] at v
  exact v

theorem paper (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α≠0) {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r) :
    let K := Geometry.quad k r 0
    (∀ h : ℝ, ∀ hh : 0<h, k≤r/h →
      (∃ Y, Family Y (Geometry.quad k (r/h)) (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
        Recovery p Y (Geometry.quad k (r/h) 0) K hh) ∧
      Evaluates (read p K h) (Local.printedLocal p k (r/h) - (h:ℂ)^(9/2:ℂ) * released p K h) ∧
      (p.c=1 → Evaluates (read p K h) (Local.printedLocal p k (r/h)))) ∧
    (0<p.c → p.c<1 → ∀ f : ℝ → ℂ, (∀ᶠ h in pos0, Evaluates (read p K h) (f h)) → ∀ z : ℂ,
      ¬ Tendsto (fun h : ℝ => (Local.printedLocal p k (r/h) - f h) / (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 z)) := by
  intro K
  obtain ⟨Y,G⟩ := Geometry.realizable hk hr
  have m := Common.sorted_quad hk hr kr
  obtain ⟨_,a,_,b⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  have t : mag (Geometry.quad k r 0 1) = k := a
  have y : mag (Geometry.quad k r 0 3) = r := b
  constructor
  · intro h hh z
    have u := check p G hl ha hh (by rw [m,t,y];exact z)
    have v (c : p.c=1) := special p G hl ha c hh (by rw [m,t,y];exact z)
    simp only [m,t,y] at u v
    exact ⟨realization p g pot hg hk hr hh z,u,v⟩
  · intro hc hn f hf z
    have v := discrepancy p G hl ha hc hn f (by rw [m];exact hf) z
    simpa only [m,t,y] using v
end MWZ.Join
