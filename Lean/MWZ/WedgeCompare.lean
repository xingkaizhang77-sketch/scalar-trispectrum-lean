module
public import MWZ.WedgePast
/-! Reconcile two subtractions of the original integral and identify the moving boundary difference with the homogeneous spectrum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hj : 0<mag (K 1))
def earlier : Amps := fun q u => Join.packet p u (Common.arm p (K 1) q)
def residue : Amps := fun q u =>
  deltaWeight p.m 1 u u * Flux.residue p (mag (K 1)) q true (index p.m u)

lemma read_edge (hp : 0<p.l) :
    Reads (fun w => flux p K hj w.a q u) (residue p K q u) :=
  (Mean.from_past p hj q hp true u).scale _

include hj in
lemma read_direct (hp : 0<p.l) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) :
    Reads (fun w => frozen p K w.a q u) (earlier p K q u) :=
  (Join.weighted p q u hj al hz hp).earlier

lemma spectrum :
    synthesis p (answer p K (residue p K)) h = released p K h := by
  simp only [synthesis,answer,residue,released,finalCoeff]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
  rw [Flux.weights r _ _ (Flux.neg p b _)]

lemma total :
    synthesis p (answer p K (earlier p K + residue p K)) h =
      Join.sum p K h + released p K h := by
  rw [← spectrum p K]
  simp only [synthesis,answer,Pi.add_apply,Join.sum,Join.answer,earlier,add_mul,mul_add,
    Finset.sum_add_distrib]

def factored (e : ℝ) (w : Cutoffs) (h : ℝ) :=
  Join.integral w p K e h - Common.timeIntegral w p K e h

def subtracted (e : ℝ) (w : Cutoffs) (h : ℝ) :=
  Join.integral w p K e h - Tilt.integralSum p K w e h

def transfer (e : ℝ) (w : Cutoffs) (h : ℝ) :=
  Common.timeIntegral w p K e h - Tilt.integralSum p K w e h

variable (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1))
include hk hl

lemma factor_eq (hh : 0<h) : factored p K e w h = pair w p K e h (direct p K) := by
  rw [factored,Join.regroup w p K hk hl hh,add_sub_cancel_right]
  rfl

include al hj

lemma sub_eq (hh : 0<h) : subtracted p K e w h = pair w p K e h (finite p K) := by
  rw [subtracted,original w p K hk hl hj al hh,add_sub_cancel_right]

lemma move_eq (hh : 0<h) : transfer p K e w h = pair w p K e h (edge p K) := by
  rw [transfer,Common.raw_input w p K (al.symm ▸ hj) hj hk hl al hh,Common.rest,
    add_sub_cancel_left,addition w p K hk hl hh]

end MWZ.Wedge
