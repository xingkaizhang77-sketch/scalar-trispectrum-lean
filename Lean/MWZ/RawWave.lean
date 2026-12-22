module
public import MWZ.RawScale
public import MWZ.RawInside
/-! Combine all four components with the entire remaining ordering
before comparing to the signed waveform. No individual phase has to
approach a limit. The four external magnitudes can be arbitrarily
far apart between the two pairs. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Span MWZ.Spectrum
abbrev Args := Past.Arg × ℝ × ℝ
abbrev pathAll := Past.Flow.curry (pos0.curry pos0)

def terms (s : ℝ) (B : Mom) (x : Past.Arg) (y : ℝ × ℝ) :=
  let w := frame x.2.1.1 x.2.1.2
  let h := x.2.2
  let K := Span.change B h
  Shared.simultaneous (kept p s K) y.1 y.2 + timeIntegral w p B x.1 h

def differenceAt (s : ℝ) (B : Mom) (x : Past.Arg) (y : ℝ × ℝ) :=
  let w := frame x.2.1.1 x.2.1.2
  let h := x.2.2
  let K := Span.change B h
  (terms p s B x y - (h:ℂ)^3 * Tilt.leading p B w x.1 -
    Moving.paper p (K 1) (K 3) s) / (h:ℂ)^(9/2:ℂ)

lemma at_fixed (s : ℝ) (B : Mom) (x : Past.Arg)
    (R : ∀ w, timeIntegral w p B x.1 x.2.2 = rest w p B x.1 x.2.2)
    (g : let K := Span.change B x.2.2
         Joint (kept p s K) (Moving.paper p (K 1) (K 3) s - Trace.harmonics p K)) :
    let h := x.2.2
    Tendsto (differenceAt p s B x) (pos0.curry pos0)
      (𝓝 (sample p B x - Trace.harmonics p (Span.change B h) / (h:ℂ)^(9/2:ℂ))) := by
  intro h
  let w := frame x.2.1.1 x.2.1.2
  let K := Span.change B h
  have v := ((((Spectrum.iterated g.limit).add_const (rest w p B x.1 h)).sub_const
    ((h:ℂ)^3 * Tilt.leading p B w x.1)).sub_const
      (Moving.paper p (K 1) (K 3) s)).div_const ((h:ℂ)^(9/2:ℂ))
  convert v using 2
  · dsimp only [differenceAt,terms];rw [R]
  simp only [sample,h,w,K,sub_div,add_div]
  abel

include H in
lemma actual_time (w : Cutoffs) {h : ℝ} (hh : 0<h) (e : ℝ) :
    timeIntegral w p (sortedMom (X 0)) e h = rest w p (sortedMom (X 0)) e h :=
  raw_input w p _ (Trace.pos H 0) (Trace.pos H 1) (Trace.pos H 2) (Trace.pos H 3)
    (Trace.aligned H).1.1 hh

include H in
theorem full (hl : 0<p.l) (ha : p.α≠0) (s : Past.Arg → ℝ)
    (hs : ∀ᶠ x in Past.Flow, 0<s x) :
    let B := sortedMom (X 0)
    Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2 + released p B z.1.2.2)
      pathAll (𝓝 0) := by
  intro B
  apply Spectrum.cascade (removal p H)
  filter_upwards [Past.ratio.eventually (scaled_read p H hl ha),hs,
    Past.ratio.eventually self_mem_nhdsWithin] with x g h u
  have v := (at_fixed p (s x) B x (fun w => actual_time p H w (mem_Ioi.mp u) x.1) (g (s x) h)).add_const (released p B x.2.2)
  have d : (x.2.2:ℂ)^(9/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (mem_Ioi.mp u).ne'))
  rw [exact_scale p B (Trace.pos H 1) (Trace.pos H 3) (mem_Ioi.mp u),
    mul_div_cancel_left₀ _ d,sub_add_cancel] at v
  exact v

lemma drop {f : Past.Arg → ℂ} {v : ℂ}
    (h : Tendsto (fun z : Args => f z.1) pathAll (𝓝 v)) : Tendsto f Past.Flow (𝓝 v) := by
  intro S hS
  have t : ∀ᶠ x in Past.Flow, ∀ᶠ _ in pos0.curry pos0, f x ∈ S := h hS
  apply t.mono
  intro x z
  have zz : ∀ᶠ _ in pos0, ∀ᶠ _ in pos0, f x ∈ S := z
  exact zz.exists.choose_spec.exists.choose_spec

include H in
theorem nonconstant (hl : 0<p.l) (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1)
    (s : Past.Arg → ℝ) (hs : ∀ᶠ x in Past.Flow, 0<s x) (a : ℂ) :
    let B := sortedMom (X 0)
    ¬Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2) pathAll (𝓝 a) := by
  intro B h
  have u := (full p H hl ha s hs).sub h
  apply Spectrum.distinct p B (Trace.pos H 1) (Trace.pos H 3) hl ha hc hn (0-a)
  apply Past.back
  apply drop
  exact u.congr (fun _ => by abel)

include H in
theorem special (hl : 0<p.l) (ha : p.α≠0) (h1 : p.c=1)
    (s : Past.Arg → ℝ) (hs : ∀ᶠ x in Past.Flow, 0<s x) :
    let B := sortedMom (X 0)
    Tendsto (fun z : Args => differenceAt p (s z.1) B z.1 z.2) pathAll (𝓝 0) := by
  intro B
  apply Spectrum.cascade (removal p H)
  filter_upwards [Past.ratio.eventually (scaled_read p H hl ha),hs,
    Past.ratio.eventually self_mem_nhdsWithin] with x g h u
  have v := at_fixed p (s x) B x (fun w => actual_time p H w (mem_Ioi.mp u) x.1) (g (s x) h)
  dsimp only at v
  rw [Trace.zero p (Span.change B x.2.2) (Trace.pos H 1)
    (Mean.pos (mem_Ioi.mp u) (Trace.pos H 3)) h1,zero_div,sub_zero] at v
  exact v
end MWZ.Common
