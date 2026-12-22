module
public import MWZ.ExchangeChargedAlign
public import MWZ.ExchangeDirectAbel
public import MWZ.AttachTotal

/-! All placements of all four topologies at fixed soft momentum.
Both orders of the two hard legs in (c) and all cyclic images are retained. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSingle
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.ExchangeBox MWZ.ExchangeCharged MWZ.ExchangeSurface Clock.Bulk.SK
open MWZ.Attach (cycle)
open Clock.Paper
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom}

def integrated (p : Model) (B : ℂ) (X : ℝ → Mom) (r t i q e : ℝ) :=
  Triangle.norm r t i * ExchangeDirect.released p B (cycle ∘ cycle ∘ X) e q +
  Triangle.norm r t i * (currentB p X q e + currentB p (cycle ∘ X) q e +
    currentB p (cycle ∘ cycle ∘ X) q e) +
  sumE p B X r t i q e +
  Triangle.norm r t i * (currentC p (cycle ∘ X) q e + currentC p (cycle ∘ cycle ∘ X) q e +
    currentC p X q e)

structure Placed (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) (r t i v : ℝ) : Prop where
  direct : ExchangeDirect.OrderedD p B K (-v) r t i X
  neutral : AllE p B K X (-v) r t i
  first : Aligned p B K X r t (-v)
  second : Aligned p B (cycle K) (cycle ∘ X) t i (-v)
  third : Aligned p B (cycle (cycle K)) (cycle ∘ cycle ∘ X) i r (-v)
  physical : Terminal (integrated p B X r t i) (-v) (AppendixB.coef p.c p.l p.m v r t i)

theorem combine (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (k : Attach.Triplet K r t i) (hv : (-v)^2=p.m^2) (hs : r+t+i=1)
    (ar : 2*r<1) (at' : 2*t<1) (au : 2*i<1)
    (d : ExchangeDirect.OrderedD p (f 0) K (-v) r t i X)
    (e : AllE p (f 0) K X (-v) r t i)
    (x : Aligned p (f 0) K X r t (-v))
    (y : Aligned p (f 0) (cycle K) (cycle ∘ X) t i (-v))
    (z : Aligned p (f 0) (cycle (cycle K)) (cycle ∘ cycle ∘ X) i r (-v)) :
    Placed p (f 0) K X r t i v := by
  refine ⟨d,e,x,y,z,?_⟩
  obtain ⟨A,ta,ka⟩ := x.2.1
  obtain ⟨B,tb,kb⟩ := y.2.1
  obtain ⟨C,tc,kc⟩ := z.2.1
  obtain ⟨D,td,kd⟩ := x.2.2
  obtain ⟨E,te,ke⟩ := y.2.2
  obtain ⟨F,tf,kf⟩ := z.2.2
  obtain ⟨G,tg,kg⟩ := e.2.2.2
  let N := Triangle.norm r t i
  have h₁ := ((d.2.1.add (((ta.add tb).add tc).scale N)).add tg).add (((te.add tf).add td).scale N)
  have h₂ := ((d.2.2.add (((ka.add kb).add kc).scale N)).add kg).add (((ke.add kf).add kd).scale N)
  have s := Attach.result h hp ha hv k (Attach.nz (by simpa using hv : v^2=p.m^2)) hs ar at' au
  rw [s.unique h₂]
  exact h₁

end MWZ.ExchangeSingle
