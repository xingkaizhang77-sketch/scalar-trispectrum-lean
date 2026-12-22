module
public import MWZ.MomentBridge
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k r : ℝ}
  (hk : 0<k) (hr : 0<r)

def waves : Wedge.Amps := fun q i =>
  Join.packet p i (Common.arm p (Geometry.quad k r 0 1) q) *
    Tie.current p (Tie.quad hk hr).2.2.2.2.1 (Tie.quad hk hr).2.2.2.2.2.1 (!q) (!i) W.b

include hb hp in
theorem factor {D : ℝ → ℝ} (hd : Tendsto D pos0 pos0) :
    let K := Geometry.quad k r 0
    Tendsto (fun h : ℝ => Tie.pieces W p K (Tie.quad hk hr).1 (Tie.quad hk hr).2.1 (D h) h /
      (h:ℂ)^(9/2:ℂ) - Wedge.synthesis p (waves W p hk hr) h) pos0 (𝓝 0) := by
  intro K
  obtain ⟨hl,eq,hz,hm,hn,he,hv,_⟩ := Tie.quad hk hr
  have individual (q i : Bool) : Tendsto (fun h : ℝ =>
      Join.packet p i (Tie.shifted p hl eq q (h*W.b)) *
        latter p (!q) (!i) (h*W.b) (D h/h) (Mean.up h (K 2)) (Mean.up h (K 3)) /
          (h:ℂ)^(9/2:ℂ) - wave p q i h * waves W p hk hr q i) pos0 (𝓝 0) := by
    have u : Tendsto (fun δ => Join.right W p q i δ (K 2) (K 3)) pos0
        (𝓝 (Tie.current p hn he (!q) (!i) W.b)) := by
      apply (Pure.Far.release W hb p hp hn he hv (!q) (!i)).congr'
      filter_upwards with δ
      unfold latter Join.right
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases z with x|⟨_|_,y⟩ <;> simp only [Tilt.osc,Tilt.sumEnd,Bool.not_not,OpenEnd.right,
        OpenEnd.final,mul_one,Tilt.second,K]
    have m := (((Tie.packet_future p hl eq q hz hp i).comp (Mean.towards W.hb)).mul
      (u.comp hd)).sub_const (waves W p hk hr q i)
    unfold waves at m
    rw [sub_self] at m
    have t := m.norm
    rw [norm_zero] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [self_mem_nhdsWithin] with h hx
    have g := mem_Ioi.mp hx
    have a : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr g.ne'))
    rw [Tie.shifted_right W p q hm hn i g,Join.normPhase,mul_assoc ((h:ℂ)^(9/2:ℂ)),
      mul_left_comm,mul_div_cancel_left₀ _ a,mul_left_comm,← mul_sub,norm_mul,
      Spectrum.unit p q i g,one_mul]
    exact le_rfl
  have z := tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    individual q i
  simpa only [Tie.pieces,Wedge.synthesis,Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const_zero] using z

end MWZ.Moment

