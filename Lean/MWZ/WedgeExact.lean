module
public import MWZ.WedgeArms
/-! The identical finite window on both sides. The full ordered integral exactly equals the individually subtracted term plus the clean commutator. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hk : 0<mag (K 2)) (hl : 0<mag (K 3))
include hk hl in
lemma attach (hh : 0<h) (z : Tag) :
    Common.contribution w p q (K 0) (K 1) e (K 2) (K 3) z h =
      ∑ u : Bool, edge p K q u (phys w hh) *
      Tilt.sumEnd p q (Mean.up h (K 2)) (Mean.up h (K 3))
        (fun _ => Switch.signed (phys w hh) (e/h) (index p.m (!u))) z := by
  have t {n} {G : Weight n} (r : Fin n) (hr : acceptable (phys w hh) G) :=
    Trace.emit (phys w hh) p r (Common.edgeAt w p (K 0) (K 1) q h) (Common.regular _ (e/h) hr)
  rcases z with x|⟨_|_,y⟩ <;>
    simp only [Common.contribution,Common.attach,dite_eq_left hh,Tilt.sumEnd,edge,Switch.signed]
  · simpa only [Common.edgeAt,dite_eq_left hh] using
      t 0 (direct_reg _ p (Mean.up h (K 2)) (Mean.up h (K 3)) (!q) x)
  · simpa only [Common.edgeAt,dite_eq_left hh] using
      t 0 (mix_reg _ p (Mean.up h (K 2)) _ (Mean.pos hh hl) (!q) y)
  · simpa only [Common.edgeAt,dite_eq_left hh] using
      t 0 (mix_reg _ p (Mean.up h (K 3)) _ (Mean.pos hh hk) (!q) y)

include hk hl in
lemma addition (hh : 0<h) :
    Common.addition w p K e h = pair w p K e h (edge p K) := by
  simp only [Common.addition,attach _ _ _ _ hk hl hh,pair,dite_eq_left hh,
    Switch.fold,Bool.not_not,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma separate :
    pair w p K e h (finite p K) =
      Join.adjusted w p K e h + pair w p K e h (edge p K) := by
  simp only [add,Join.adjusted,Join.part,pair,direct,Pi.add_apply,
    add_mul,Finset.sum_add_distrib]
  split <;> simp

include hk hl in
theorem original (hj : 0<mag (K 1)) (al : mag (K 0) = mag (K 1)) (hh : 0<h) :
    Join.integral w p K e h = pair w p K e h (finite p K) + Tilt.integralSum p K w e h := by
  rw [Join.regroup w p K hk hl hh,Common.raw_input w p K (al.symm ▸ hj) hj hk hl al hh,
    Common.rest,addition _ _ _ hk hl hh,separate]
  abel

end MWZ.Wedge
