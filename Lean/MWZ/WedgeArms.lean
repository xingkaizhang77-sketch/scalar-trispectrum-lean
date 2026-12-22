module
public import MWZ.WedgeRead
/-! Exact mixed surface difference and its fixed-initial-time limit with the unequal weights of the local channel. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hj : 0<mag (K 1))
def direct : Input :=
  fun q u v => Join.packet p u (Common.actual p (K 0) (K 1) q v)
def edge : Input :=
  fun q u v => deltaWeight p.m 1 u u * Common.diff p (K 0) (K 1) q v true (index p.m u)
def finite : Input :=
  fun q u v => Join.packet p u (Local.fp p (K 0) (K 1) q v)
def frozen (a : ℝ) : Amps :=
  fun q u => Join.earlier p q u (K 0) (K 1) a
def flux (a : ℝ) : Amps :=
  fun q u => Spectrum.left p hj q a u

lemma add : finite p K = direct p K + edge p K := by
  funext b c v
  have z := Common.weights p (K 0) (K 1) b v (index p.m c)
  rw [sumAt,add_comm] at z
  have j := eq_neg_of_add_eq_zero_left z
  simp only [finite,direct,edge,Pi.add_apply,← Common.fix,Join.packet,
    Fintype.sum_bool,amp,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
    Fintype.sum_unique,Bool.not_true,Bool.not_false,Bool.not_not,ite_true,Bool.false_eq_true,
    ite_false,j]
  ring

variable {a : ℝ} (ha : a<0) (al : mag (K 0) = mag (K 1))
    (hz : K 0 + K 1 = 0) (hp : 0<p.l)
include ha hj al

lemma surface : regular (edge p K) a (flux p K hj a) := by
  intro b c
  apply ((Flux.late p hj b true al ha (Flux.index_sq c p)).const_mul
    (deltaWeight p.m 1 c c)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [edge,window_eq ha (mem_Iio.mp ht),Common.diff,Surface.identify p b true
    (Flux.index_sq c p),dite_eq_left (mem_Iio.mp ht)]

include hz hp
lemma base_end : regular (direct p K) a (frozen p K a) := by
  intro b c
  apply ((Join.weighted p b c hj al hz hp).converges a ha).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Join.closing,dite_eq_left (show a < 0 ∧ t < 0 from ⟨ha,ht⟩),direct,window_eq ha (mem_Iio.mp ht)]

lemma finite_end : regular (finite p K) a (frozen p K a + flux p K hj a) := by
  rw [add]
  intro b c
  exact (base_end p K hj ha al hz hp b c).add (surface p K hj ha al b c)

end MWZ.Wedge
