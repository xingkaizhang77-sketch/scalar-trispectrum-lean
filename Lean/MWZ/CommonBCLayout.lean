module
public import MWZ.CommonBCCurrent
public import MWZ.CommonBCGradient
public import MWZ.CommonBCMixed
/-! Row-by-row comparison at positive soft momentum and outer
switch. Non-derivative direct vertices require the common subtraction
and are handled separately. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Attach (cycle)

lemma Stable.add {F G : ℝ → Wave} {U V : Wave} (m : Stable F U) (n : Stable G V) :
    Stable (fun b x => F b x + G b x) (fun x => U x + V x) := by
  refine ⟨fun b hb => (m.inner b hb).add (n.inner b hb),m.full.add n.full,?_⟩
  rw [integral_add m.full n.full]
  apply (m.limit.add n.limit).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (integral_add (m.inner b hb) (n.inner b hb)).symm

structure Placed (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  currents : ∀ o a, Reached p K q o a
  neutral : ∀ a e, 0<e → Stable (commonE p K a q e) (ExchangeSurface.wickE p B K a q e)

structure Bis (p : Model) (B : ℂ) (i j u : ℝ → Vec) (q : ℝ) : Prop where
  mixed : ∀ a e, 0<e → Stable (commonU p i j u a q e) (ExchangeSqueezed.surfaceU p B i j u a q e)
  gradient : ∀ a e, 0<e → Stable (commonG p i j u a q e) (ExchangeGradient.original p B i j u a q e)

lemma Bis.slope {B : ℂ} {i j u : ℝ → Vec} {q : ℝ} (w : Bis p B i j u q) :
    ∀ e, 0<e → Stable (fun b x => commonG p i j u false q e b x + commonG p i j u true q e b x)
      (fun x => ExchangeGradient.original p B i j u false q e x +
        ExchangeGradient.original p B i j u true q e x) :=
  fun e he => (w.gradient false e he).add (w.gradient true e he)

structure Rows (p : Model) (Z : ℝ → Mom) (i j u : ℝ → Vec) : Prop where
  currents : ∀ᶠ q in pos0, Placed p p.BG (Z q) q ∧ Placed p p.BG (cycle (Z q)) q ∧
    Placed p p.BG (cycle (cycle (Z q))) q
  mixed : ∀ᶠ q in pos0, Bis p p.BG i j u q ∧ Bis p p.BG j i u q

variable {K : Mom} {q R : ℝ} {g : Action.Grad} {pot f U : Wave} {i j s : ℝ → Vec}

theorem bis (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (m : ExchangeSqueezed.Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Bis p (f 0) i j s q :=
  ⟨fun a _ he => mixedU h hp ha m hq hi hj a he,fun a _ he => gradient h hp ha m hq hi hj a he⟩

end MWZ.CommonBC
