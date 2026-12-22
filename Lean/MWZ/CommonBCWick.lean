module
public import MWZ.CommonBCWickPaths
public import MWZ.CommonBCWickC
/-! Wick contractions of all leaf times, before and after identifying
the common observation surface with the upper limit of the remaining
current integrals. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray radial)
open MWZ.ExchangeBox (bridge pairBase)
open MWZ.BDOrderBC (lightD lightC OpenLegs)
variable {q y e : ℝ} {K : Mom} {g : Action.Grad} {pot f U : Wave}
  {A : ℂ} {F : Cutoffs → ℂ} {j s : Vec}

open MWZ.Attach (cycle)

structure WickB (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  direct : ∀ a b x, x≤b → b<0 →
    WickEnd b (fun w => ((p.Λ:ℂ)^3/p.α) * stripD p B K q a x w)
      (lightD p a K x * centeredAt p (ray q) a b x)
  neutral : ∀ a b x, x≤b → b<0 → ∀ e : ℝ,
    WickEnd b (fun w => damping e (-x) / (x:ℂ)^4 * stripE p B K q a x w)
      (commonE p K a q e b x)
  currents : ∀ o a b x y, x≤b → y≤b → b<0 →
    WickEnd b (stripCurrent p B K q o a x y) (rawAt p K q o a b x y)

lemma pointB (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (l : OpenLegs K q) (hq : 0<q) : WickB p (f 0) K q :=
  ⟨fun a _ _ hx hb => endD h hp ha l hq a hx hb,fun a _ _ hx hb e => endE h hp l hq a hx hb e,
    fun o a _ _ _ hx hy hb => endCurrent h hp l hq a hx hy hb o⟩

theorem wickB {D : Central.Data} {X : ℝ → Mom} {s : ℝ → Vec}
    (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) :
    ∀ᶠ q in pos0, WickB p p.BG (GeneralB.frame X s q) q ∧
      WickB p p.BG (cycle (GeneralB.frame X s q)) q ∧
      WickB p p.BG (cycle (cycle (GeneralB.frame X s q))) q := by
  obtain ⟨f,U,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  rw [←bg]
  filter_upwards [BDOrderBC.opened m,self_mem_nhdsWithin] with q l hq
  exact ⟨pointB h hp ha l.1 hq, pointB h hp ha l.2.1 hq, pointB h hp ha l.2.2 hq⟩
end MWZ.CommonBC
