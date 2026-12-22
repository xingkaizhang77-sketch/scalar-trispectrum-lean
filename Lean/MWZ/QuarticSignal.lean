module
public import MWZ.QuarticMatch
/-! Compare only the specified exchange channel and the four attachments of (d). No assertion about the other routes. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hl : 0<p.l) {i : ℝ → Vec} {j : Vec} (hi : ∀ k:ℝ, 0<k → mag (i k)=k)
    (hj : mag j=1)

open MWZ.Pure MWZ.LogPlane MWZ.Probe
def signal (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (k : ℝ) :=
  ∑ b : Bool, (term p z i j k b + conj (term p z i j k b))

def difference (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (k : ℝ) :=
  ∑ b : Bool, let d := (1 - ratio p (index p.m (!b))) * term p z i j k b
              d + conj d

lemma dilation (hk : 0<k) (z : ℂ) (b : Bool) :
    term p z i j k b =
      (k:ℂ)^3 * (R p k * tone (index p.m (!b)) k * result p z i j (index p.m (!b))) := by
  rw [term,carrier hk,ofReal_cpow hk.le,←mul_assoc,←mul_assoc,←cpow_natCast,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hk.ne')]
  push_cast
  rw [show (3:ℂ)+3/2=9/2 by norm_num]

include h hl hi hj

theorem compose (hk : 0<k) (ha : p.α≠0) :
    signal p (f 0) i j k - Trace.harmonics p (Span.change ref k) =
      difference p (f 0) i j k := by
  rw [signal,Trace.harmonics,difference,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [scaled h hl hi hj hk b ha]
  simp only [sub_mul,one_mul,map_sub]
  ring

variable {θ s : ℝ} (ht : Allowed θ θ) (hs : 0<s) (hk : 0<k) (hr : k<1) (ha : p.α≠0)
include ht hk hr ha

theorem local_sum :
    (k:ℂ)^(9/2:ℂ)*Cross.lateRead θ p 1 1 1 k + signal p (f 0) i j k =
      Local.printedLocal p 1 (1/k) + difference p (f 0) i j k := by
  have m := (Cross.sectors ht p hl one_pos one_pos one_pos hk ((lt_div_iff₀ hk).mpr
    (by simpa using hr)) ha).1
  rw [m,←compose h hl hi hj hk ha,ref]
  ring

include hs in
theorem with_exchange :
    Cross.waveform θ p 1 1 s k + signal p (f 0) i j k =
      Tie.printed p 1 1 s k + difference p (f 0) i j k := by
  rw [Cross.paper ht p hl one_pos one_pos hs hk ((lt_div_iff₀ hk).mpr
    (by simpa using hr)) ha,←compose h hl hi hj hk ha,ref]
  ring
end MWZ.Quartic
