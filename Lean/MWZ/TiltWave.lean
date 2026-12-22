module
public import MWZ.TiltCoefficient
/-! First the hard ratio, then *joint* endpoint removal. This
fixed-positive-switch result uses no appendix coefficients. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Probe MWZ.Order MWZ.Spectrum MWZ.FiniteCollapsed
abbrev scan := surfaces.curry pos0
variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3))
  {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D e : ℝ} (H : Family Y X a d D)

def tested (e : ℝ) (t : (ℝ × ℝ) × ℝ) :=
  let w := frame t.1.1 t.1.2
  let h := t.2
  (integralSum p K w e h - (h:ℂ)^3 * leading p K w e) / (h:ℂ)^(9/2:ℂ)

def harmonics (e h : ℝ) := ∑ q : Bool, ∑ u : Bool, wave p q u h * result p q u K e

include h2 h3 hj in
theorem match_coefficients (hlam : 0<p.l) (he : 0<e) (he' : e≤1) :
    Tendsto (fun t => profile p K hj (frame t.1.1 t.1.2) e t.2 - harmonics p K e t.2)
      scan (𝓝 0) := by
  have x : Tendsto Prod.fst scan surfaces := tendsto_fst.mono_left curry_le_prod
  have y : Tendsto Prod.snd scan pos0 := tendsto_snd.mono_left curry_le_prod
  have v (q u : Bool) : Tendsto (fun t => wave p q u t.2 *
      strength p K hj (frame t.1.1 t.1.2) q u e - wave p q u t.2 * result p q u K e)
      scan (𝓝 0) := by
    have j := (((joint_coeff p q u K hj h2 h3 he he' hlam).comp x).sub_const (result p q u K e)).norm
    rw [sub_self,norm_zero] at j
    apply squeeze_zero_norm' _ j
    filter_upwards [y.eventually self_mem_nhdsWithin] with t ht
    rw [← mul_sub,norm_mul,unit p q u ht,one_mul]
    exact le_rfl
  simpa only [profile,harmonics,← Finset.sum_sub_distrib,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun u _ => v q u

include H in
theorem waveform (hlam : 0<p.l) (he : 0<e) (he' : e≤1) :
    let K := sortedMom (X 0)
    Tendsto (fun t => tested p K e t + harmonics p K e t.2) scan (𝓝 0) := by
  intro K
  have j : Tendsto (fun t => tested p K e t +
      profile p K (Trace.pos H 1) (frame t.1.1 t.1.2) e t.2) scan (𝓝 0) := by
    intro S hS
    rw [mem_map,mem_curry_iff]
    exact Eventually.of_forall fun y => expansion p H (frame y.1 y.2) he hS
  have k := j.sub (match_coefficients p K (Trace.pos H 1) (Trace.pos H 2) (Trace.pos H 3)
    hlam he he')
  rw [sub_zero] at k
  exact k.congr (fun _ => by abel)

include H in
theorem special (hlam : 0<p.l) (hc : p.c=1) (he : 0<e) (he' : e≤1) :
    Tendsto (tested p (sortedMom (X 0)) e) scan (𝓝 0) := by
  apply (waveform p H hlam he he').congr
  intro t
  simp [harmonics,result,Flux.residue,Flux.spread,multiplier,hc]
end MWZ.Tilt
