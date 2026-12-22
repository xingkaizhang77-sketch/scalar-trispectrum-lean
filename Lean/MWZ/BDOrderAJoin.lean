module
public import MWZ.BDOrderAGap

/-! Transfer fixed-surface control of the upper-minus-lower flux
to the full comparison with the original real reference. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Window MWZ.Orders MWZ.BDOrderBC
open MWZ.Spectrum (pos0)
set_option maxHeartbeats 600000

theorem link_exact (p : Model) {j : Vec} (hj : 0<mag j) (q a : Bool) {v : ℝ}
    (hv : v^2=p.m^2) (R : Orders.Field)
    (h : ∀ᶠ θ in pos0, ∀ b, b<0 → Tendsto (fun T => R θ (T,b) - flat p j q a v θ (T,b))
      atBot (𝓝 (realGap p hj q a v b))) : Rel (realBefore p j q a v) R := by
  filter_upwards [flat_rel p hj q a v,h] with θ r d
  intro b hb
  obtain ⟨x,⟨A,c,k⟩,l⟩ := r b hb
  obtain ⟨G,s,t⟩ := before_gap p hj q a hv b hb
  refine ⟨_,⟨_,s.add c,?_⟩,?_⟩
  · filter_upwards [t,k] with ε j v
    simpa only [sub_add_cancel] using j.add v
  · simpa only [sub_add_cancel] using (d b hb).add l

theorem linked_original {p : Model} {K : Mom} {s : ℝ} {P : Bool → Wave}
    (hp : External.Physical p P) (ha : p.α ≠ 0)
    (cfg : LogPlane.legal K) {f : Ref}
    (h : ∀ n : ℕ, n<4 → linked realBefore f p (K n)) :
    Rel (fun e w => General.Protocol.two (Orders.A.independent e w) p K s)
      (purePair f p K s) :=
  by rw [← realBefore_eq]
     exact pure_rel hp ha cfg h

end MWZ.BDOrderA.Native
