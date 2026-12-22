module
public import MWZ.LineExtract
/-! Read Appendix C from the signed Wick ledger itself. Remove the
soft mixing window at fixed other times. Take k→0 at fixed hard
damping and closing time, then x→0, then e→0. No joint-limit claim. -/
open Complex Filter Clock Clock.Bulk Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Spectrum

theorem paper (p : Model) (g : Action.Grad) (pot : Wave)
    (hl : 0<p.l) (ha : p.α ≠ 0) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (eq : mag i = mag j) (hz : i+j=0) {s : ℝ → Vec} (hs : ∀ k, 0<k → mag (s k) = k) :
    ∀ f v : Wave, EOM p g pot f v →
      (∀ e x : ℝ, 0<e → 0<x → Tendsto (cube p (f 0) i j s e x) pos0 (𝓝 (baseline p i j e x))) ∧
      Tendsto (fun t => extracted p (f 0) i j s t.1.1 t.1.2 t.2 -
        ↑(t.2^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) t.2))
        sequential (𝓝 0) := by
  intro f v h
  obtain ⟨P,hp⟩ := produce p hl
  refine ⟨fun _ _ => leading h hp hi hj hs,?_⟩
  apply (External.squeezed hp ha hi hj eq hz).congr'
  rw [EventuallyEq,eventually_curry_iff,eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with e he
  filter_upwards [self_mem_nhdsWithin] with x hx
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact congrArg (fun z => z - _) (extract h hp hi hj hs he hx hk).symm

theorem from_action (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α ≠ 0) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (eq : mag i = mag j) (hz : i+j=0) {s : ℝ → Vec} (hs : ∀ k, 0<k → mag (s k) = k) :
    ∃ f v : Wave, EOM p g pot f v ∧
      (∀ t, Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric t) f) ∧
      (∀ e x : ℝ, 0<e → 0<x → Tendsto (cube p (f 0) i j s e x) pos0 (𝓝 (baseline p i j e x))) ∧
      Tendsto (fun t => extracted p (f 0) i j s t.1.1 t.1.2 t.2 -
        ↑(t.2^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) t.2))
        sequential (𝓝 0) := by
  obtain ⟨f,v,hf⟩ := Action.bounded_solution p.α pot hg p.scale_pos p.principal
  have h : EOM p g pot f v := ⟨hg,hf⟩
  exact ⟨f,v,h,at_metric h,paper p g pot hl ha hi hj eq hz hs f v h⟩
end MWZ.External
