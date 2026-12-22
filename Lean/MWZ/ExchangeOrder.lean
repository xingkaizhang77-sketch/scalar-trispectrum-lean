module
public import MWZ.ExchangeDiffEnds

/-! Real-time statement of the ordered limits in the collapsed channel.
For each projection the initial cutoff is removed both on the original
tree sum and on its leading expression. At fixed nonzero momentum the
real switching parameter then goes to zero. The common final-time
subtraction cancels in the difference before the closing surface moves.
The last limit, in momentum, concerns this fully released difference. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Pure MWZ.Probe MWZ.Moving

def PhysicalOrder (p : Model) (k r : ℝ) : Prop :=
  ∀ θ : ℝ, Allowed θ θ → ∀ b : Bool,
  (∀ᶠ s in pos0,
    (∀ w : Cutoffs, ∀ e : ℝ, 0<e → e≤1 →
      Tendsto (fun y => Sample.channelPart (clip w y) p e 0 (Geometry.quad k r) s b)
        atBot (𝓝 (six w p k r e 0 0 s b)) ∧
      Tendsto (fun y => leading (clip w y) p k r e 0 s b)
        atBot (𝓝 (target w p k r e 0 s b))) ∧
    (∀ w : Cutoffs, -1≤w.b →
      Tendsto (fun y => (Pure.group w θ p k r s 0 y + (if b then -1 else 1) *
        Pure.group w θ p k r (shift p.m s) 0 y)/2) atBot
          (𝓝 (Exchange.physical w θ p k r b s)) ∧
      Tendsto (fun e => six w p k r e 0 0 s b) pos0 (𝓝 (Exchange.physical w θ p k r b s)) ∧
      Tendsto (fun e => target w p k r e 0 s b) pos0 (𝓝 (Exchange.baseTerm w p k r b s))) ∧
    (∀ᶠ x in pos0, Tendsto (switchedError (surface x) p k r b s) pos0
      (𝓝 (afterPast p k r b s x))) ∧
    Tendsto (afterPast p k r b s) pos0 (𝓝 (afterEnds p k r b s))) ∧
  Tendsto (afterEnds p k r b) pos0 (𝓝 0)

theorem order (p : Model) {k r : ℝ} (hk : 0<k) (hr : 0<r) : PhysicalOrder p k r := by
  intro θ h b
  obtain ⟨t,v⟩ := release h p hk hr b
  refine ⟨?_,v⟩
  filter_upwards [t,switched_limit h p hk hr b,past_uniform h p hk hr b,
    self_mem_nhdsWithin] with s u m a hs
  refine ⟨fun w e he le => ⟨(six_samples w p k r (mem_Ioi.mp hs) he
    (le_refl 0)).self_of_nhds b,exists_target w p hk hr (mem_Ioi.mp hs) he le
    (le_refl 0) b⟩,?_,?_,u⟩
  · intro w hw
    obtain ⟨_,_,_,g⟩ := Exchange.transfer w h p hk hr b
    refine ⟨a w,?_,(g s hs).1⟩
    simpa only [switchedError,at_zero,sub_add_cancel] using (m w hw).add (g s hs).1
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have y := m (surface x) (by rw [closing hx.1]; linarith [hx.2])
    unfold afterPast
    rw [y.limUnder_eq]
    exact y
end MWZ.ExchangeDiff
