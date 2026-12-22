module
public import MWZ.GeneralBPath
/-! Transfer the actual complex, two-frequency waveform at one soft
momentum at a time. The two samples used to prove Terminal on a
convergent subsequence are never identified with off-path samples. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.General MWZ.ExchangeBox MWZ.ExchangeAbel

def envelope (D : Central.Data) (p : Model) (q : ℝ) :=
  tone p.m q * ExchangeSingle.value D p (-p.m) + tone (-p.m) q * ExchangeSingle.value D p p.m

structure Signal (D : Central.Data) (p : Model) (Z : ℝ → Mom) : Prop where
  abel : ∀ᶠ q in pos0, Tendsto (sum D p Z q) pos0 (𝓝 (limUnder pos0 (sum D p Z q)))
  complex : Tendsto (fun q => limUnder pos0 (sum D p Z q) - envelope D p q) pos0 (𝓝 0)
  finite : Tendsto (fun q => ExchangeSingle.observable D p p.BG Z q -
    ExchangeSingle.target D p q) pos0 (𝓝 0)

variable {D : Central.Data} {p : Model} {X : ℝ → Mom} {s : ℝ → Vec}

lemma shape {Z : ℝ → Mom} {K : Mom} (t : ExchangeSingle.Combined D p p.BG K Z) :
    Signal D p Z := by
  have a := (t.placed (-p.m) (by rw [neg_neg])).physical
  rw [neg_neg] at a
  have b := (t.placed p.m (neg_sq _)).physical
  exact ⟨a.1,Terminal.waveform (Action.mu_pos p.principal).ne' a b,t.soft⟩

lemma observable (D : Central.Data) (p : Model) (A B : ℝ → Mom) (q : ℝ) (e : A q=B q) :
    ExchangeSingle.observable D p p.BG A q = ExchangeSingle.observable D p p.BG B q := by
  have h := same_point p D A B q e
  unfold sum at h
  rw [ExchangeSingle.observable,ExchangeSingle.observable,h]

theorem signal {g : Action.Grad} {pot : Wave} (v : General.Inputs D p g pot) (h : Path D X s) :
    Signal D p (frame X s) := by
  have b (K Y) (k : Central.route D K) (c : PhysicalPath Y K) :=
    shape (v.built.singleRead K Y k c)
  constructor
  · refine h.transfer (F:=fun Y q => Tendsto (sum D p Y q) pos0
      (𝓝 (limUnder pos0 (sum D p Y q)))) ?_ (fun K Y k c => (b K Y k c).abel)
    intro U V q e
    rw [same_point p D U V q e]
    exact id
  · apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    refine h.transfer (F:=fun Y q => limUnder pos0 (sum D p Y q) - envelope D p q ∈ S) ?_
      (fun K Y k c => (b K Y k c).complex.eventually hS)
    intro U V q e
    rw [same_point p D U V q e]
    exact id
  · apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    refine h.transfer (F:=fun Y q => ExchangeSingle.observable D p p.BG Y q -
      ExchangeSingle.target D p q ∈ S) ?_ (fun K Y k c => (b K Y k c).finite.eventually hS)
    intro U V q e
    rw [observable D p U V q e]
    exact id
end MWZ.GeneralB
