module
public import MWZ.ShoreMajor
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Both scales are independent. The time integral has a limit at each sufficiently small positive ratio. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

structure Good (F : ℝ × ℝ → ℂ) : Prop where
  near : Tendsto F Wedge.joint (𝓝 0)
  fixed : Inner.finishes F

variable {F J : ℝ × ℝ → ℂ}
lemma Good.add (h : Good F) (k : Good J) : Good (fun x => F x + J x) :=
  ⟨by simpa using h.near.add k.near, h.fixed.add k.fixed⟩
lemma Good.sub (h : Good F) (k : Good J) : Good (fun x => F x - J x) :=
  ⟨by simpa using h.near.sub k.near, h.fixed.sub k.fixed⟩
lemma Good.congr (h : Good F) (m : F =ᶠ[Wedge.joint] J) : Good J :=
  ⟨h.near.congr' m, h.fixed.congr m⟩
lemma Good.scale (h : Good F) (f : ℝ → ℂ) (M : ℝ) (t : ∀ h, 0<h → ‖f h‖ ≤ M) :
    Good (fun x => f x.1 * F x) := by
  refine ⟨?_,h.fixed.scale f⟩
  have r := h.near.norm.const_mul M
  rw [norm_zero,mul_zero] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [Wedge.start] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (t _ hx.1) (norm_nonneg _)
lemma Good.mul (h : Good F) (c : ℂ) : Good (fun x => c * F x) :=
  h.scale _ ‖c‖ fun _ _ => le_rfl
lemma sum {ι : Type} [Fintype ι] {f : ι → ℝ × ℝ → ℂ} (h : ∀ i, Good (f i)) :
    Good (fun x => ∑ i, f i x) :=
  ⟨by simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).near),
    Inner.combined fun i => (h i).fixed⟩

variable {n : ℕ} {δ : ℝ} (hd : 0<δ) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (w : ℝ) {V : ℝ → Wave} (H : Ready V)

lemma inside {t : Times n} (ht : Tilt.neg t) : ∀ᶠ b in future, t ∈ Span.region b n := by
  simp only [Span.region,Set.mem_pi,mem_univ,true_implies,eventually_all]
  exact fun i => (show ∀ᶠ b in future, b ∈ Ioo (t i) 0 from Ioo_mem_nhdsLT (ht i)).mono fun _ h => h.1.le

include H hd hg u in
theorem close (g : Integrable (Tilt.signed (δ/2) 0 G j) (Window.base Tilt.allTime n)) :
    Good (row δ G j w V) := by
  obtain ⟨M,m⟩ := major (G:=G) hd j w H
  have f := convert_row hd hg u j w H
  have i := g.norm.mul_const M
  let U := integr δ G j w V
  let ν := Window.base Tilt.allTime n
  constructor
  · have z : Tendsto (fun x => ∫ t, U x t ∂ν) Wedge.joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (f.mono fun _ r => r.1.aestronglyMeasurable) m i ?_
      filter_upwards [Tilt.support n] with t ht
      have y := (H.near _ (ht j)).const_mul (Tilt.signed δ w G j t)
      rw [mul_zero] at y
      apply y.congr'
      filter_upwards [Wedge.bt.eventually (inside ht)] with x hx
      simp only [U,integr,indicator_of_mem hx]
    rw [integral_zero] at z
    exact z.congr' (f.mono fun _ r => r.2)
  unfold Inner.finishes
  filter_upwards [f.curry,m.curry,self_mem_nhdsWithin] with h hh mh pos
  let L := fun t => limUnder future (fun b => U (h,b) t)
  have z : Tendsto (fun b => ∫ t, U (h,b) t ∂ν) future (𝓝 (∫ t, L t ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (hh.mono fun _ r => r.1.aestronglyMeasurable) mh i ?_
    filter_upwards [Tilt.support n] with t ht
    apply Inner.has.out
    obtain ⟨l,lt⟩ := H.closes _ (mul_neg_of_pos_of_neg (mem_Ioi.mp pos) (ht j))
    refine ⟨_,((lt.comp (Wedge.one (mem_Ioi.mp pos))).const_mul (Tilt.signed δ w G j t)).congr' ?_⟩
    filter_upwards [inside ht] with b hb
    simp only [U,integr,indicator_of_mem hb,Function.comp_apply]
  exact ⟨_,z.congr' (hh.mono fun _ r => r.2)⟩
end MWZ.Shore
