module
public import MWZ.SpectrumIterated
/-! Test the ordered integral itself. A zero remainder after subtracting
the analytic leading power is incompatible with this order of limits. -/
open Complex Filter Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
abbrev Times4 := ((ℝ × ℝ) × ℝ) × ℝ
def frame (a x : ℝ) : Cutoffs :=
  if g : a<0 ∧ 0<x then restrictTo a (-x) g.1 (neg_lt_zero.mpr g.2)
  else ⟨-1,-1,by norm_num,by norm_num⟩

variable (p : Model) (K : Mom)
  {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def tested (t : Times4) :=
  let w := frame t.1.1.1 t.1.2
  let h := t.2
  let e := t.1.1.2
  (integralSum p K w e h - (h:ℂ)^3 * leading p K w e) / (h:ℂ)^(9/2:ℂ)

theorem retract {Z : ℝ → ℂ} {z : ℂ} (k : Tendsto (fun t => Z t.2) path (𝓝 z)) :
    Tendsto Z pos0 (𝓝 z) := by
  intro S hS
  have y : ∀ᶠ a in (atBot : Filter ℝ), ∀ᶠ e in pos0, ∀ᶠ x in pos0, ∀ᶠ h in pos0, Z h ∈ S := k hS
  exact y.exists.choose_spec.exists.choose_spec.exists.choose_spec

include H in
theorem test (hlam : 0<p.l) :
    let K := sortedMom (X 0)
    Tendsto (fun t => tested p K t + released p K t.2) path (𝓝 0) := by
  intro K
  have v : Tendsto (fun t => tested p K t +
      profile p K (Trace.pos H 1) t.1.1.1 t.2 t.1.1.2 t.1.2) path (𝓝 0) := by
    intro S hS
    rw [mem_map,mem_curry_iff] 
    filter_upwards [physical_cuts] with y hy
    have r := expansion p H (frame y.1.1 y.2) hy.2.1
    have j : (frame y.1.1 y.2).a = y.1.1 := by rw [frame,dite_eq_left ⟨hy.1,hy.2.2⟩];rfl
    have l : -(frame y.1.1 y.2).b = y.2 := by
      rw [frame,dite_eq_left ⟨hy.1,hy.2.2⟩];exact neg_neg _
    dsimp only at r
    rw [j,l] at r
    exact r hS
  have m := v.sub (adjust p K (Trace.pos H 1) (Trace.pos H 2) (Trace.pos H 3)
    hlam (Trace.aligned H).1.2 (Trace.aligned H).2)
  rw [sub_zero] at m
  exact m.congr (fun _ => by abel)

include H in
theorem obstruction (hlam : 0<p.l) (ha : p.α ≠ 0) (hc : 0<p.c) (h1 : p.c < 1) (z : ℂ) :
    ¬Tendsto (tested p (sortedMom (X 0))) path (𝓝 z) := by
  intro r
  have v := (test p H hlam).sub r
  apply distinct p _ (Trace.pos H 1) (Trace.pos H 3) hlam ha hc h1 (0-z)
  apply retract
  exact v.congr (fun _ => by abel)

include H in
theorem one (hlam : 0<p.l) (h1 : p.c=1) :
    Tendsto (tested p (sortedMom (X 0))) path (𝓝 0) := by
  apply (test p H hlam).congr'
  filter_upwards [towards_zero.eventually self_mem_nhdsWithin] with t ht
  have f := exact_scale p _ (Trace.pos H 1) (Trace.pos H 3) (mem_Ioi.mp ht)
  rw [Trace.zero p (change (sortedMom (X 0)) t.2) (Trace.pos H 1) (Mean.pos ht (Trace.pos H 3)) h1] at f
  have j := (mul_eq_zero.mp f.symm).resolve_left
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne')))
  rw [j,add_zero]
end MWZ.Spectrum
