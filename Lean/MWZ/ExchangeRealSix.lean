module
public import MWZ.ExchangeRealRead
public import MWZ.RaySelect
/-! Quantitative terminal-surface control for the two projections,
after the past boundary has been taken at fixed nonzero momenta. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Probe MWZ.Moving MWZ.Spectrum MWZ.Sector MWZ.Pure
variable {θ k r : ℝ} (h : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r) (b : Bool)
include h hk hr

lemma all_windows :
    ∀ᶠ s in pos0, ∀ w : Cutoffs, ∀ e : ℝ, 0<e →
      six w p k r e 0 θ s b = six w p k r e 0 0 s b := by
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := Pure.physical hk hr
  have a : ∀ᶠ s in pos0, ∀ w : Cutoffs, ∀ e : ℝ, 0<e →
      triple w p k r e 0 θ s = triple w p k r e 0 0 s := by
    filter_upwards [self_mem_nhdsWithin,u,t.eventually u,(t.comp t).eventually u] with s hs x y z
    intro w e he
    have j {v : ℝ} (hv : 0<v) (q : Fits (Geometry.quad k r v) v) :=
      Pure.real w p (Action.mu_pos p.principal).ne' hv q h he (le_refl 0)
    have hs' : 0<s := hs
    simp only [Sector.triple,Probe.samples]
    rw [j hs' x,j (Probe.pos p.m hs') y,j (Probe.pos p.m (Probe.pos p.m hs')) z]
  filter_upwards [a,(Probe.scale p.m).eventually a] with s l m
  intro w e he
  unfold Sector.six
  rw [l w e he,m w e he]

lemma controls :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e≤1 →
    (∀ w, ‖six w p k r e 0 θ s b - target w p k r e 0 s b‖ ≤ C*Tilt.rate s e) ∧
    ∀ w v : Cutoffs, -1≤w.b → w.b≤v.b →
      ‖(six w p k r e 0 θ s b - target w p k r e 0 s b) -
        (six v p k r e 0 θ s b - target v p k r e 0 s b)‖ ≤
        C*Tilt.rate s e*(-w.b)^((1:ℝ)/8) := by
  obtain ⟨Y,H⟩ := Geometry.realizable hk hr
  obtain ⟨C,c,g⟩ := projected p H b
  refine ⟨C,c,?_⟩
  filter_upwards [g,all_windows h p hk hr b,self_mem_nhdsWithin] with s u a hs
  intro e he le
  have t (w : Cutoffs) : Tendsto (fun x => Sample.channelPart (clip w x) p e 0
      (Geometry.quad k r) s b - leading (clip w x) p k r e 0 s b) atBot
      (𝓝 (six w p k r e 0 θ s b - target w p k r e 0 s b)) := by
    rw [a w e he]
    exact ((six_samples w p k r (mem_Ioi.mp hs) he (le_refl 0)).self_of_nhds b).sub
      (exists_target w p hk hr (mem_Ioi.mp hs) he le (le_refl 0) b)
  obtain ⟨j,l⟩ := u e he le
  constructor
  · intro w
    exact le_of_tendsto (t w).norm (.of_forall fun x => j (clip w x))
  · intro w v hw hv
    apply le_of_tendsto ((t w).sub (t v)).norm
    filter_upwards [eventually_le_atBot w.b] with x hx
    exact l (clip w x) (clip v x)
      ((min_eq_left hx).trans (min_eq_left (hx.trans hv)).symm) hw hv

theorem six_late :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w v : Cutoffs, -1≤w.b → w.b≤v.b →
      ∀ e : ℝ, 0<e → e≤1 →
      ‖(six w p k r e 0 θ s b - target w p k r e 0 s b) -
        (six v p k r e 0 θ s b - target v p k r e 0 s b)‖ ≤
        C*Tilt.rate s e*(-w.b)^((1:ℝ)/8) := by
  obtain ⟨C,c,g⟩ := controls h p hk hr b
  exact ⟨C,c,g.mono fun _ a w v hw hv e he le => (a e he le).2 w v hw hv⟩

theorem six_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w : Cutoffs, ∀ e : ℝ, 0<e → e≤1 →
      ‖six w p k r e 0 θ s b - target w p k r e 0 s b‖ ≤ C*Tilt.rate s e := by
  obtain ⟨C,c,g⟩ := controls h p hk hr b
  exact ⟨C,c,g.mono fun _ a w e he le => (a e he le).1 w⟩
end MWZ.ExchangeReal
