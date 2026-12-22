module
public import MWZ.WedgeAveraged
/-! Isolate the equal-time contribution inside the ordered integral with a real switch at every later vertex. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hi : 0<mag (K 0)) (hj : 0<mag (K 1))
    (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1))

def contact (e h : ℝ) := pair w p K e h (fun b c _ => flux p K hj w.a b c)

def remaining (e h : ℝ) :=
  if hh : 0<h then
    ∑ q : Bool, ∑ z : Tag, Tilt.sumEnd p q (Mean.up h (K 2)) (Mean.up h (K 3))
      (fun _ G r => against (phys w hh) (Tilt.tilt (e/h) G) r
        (Trace.residual p hi hj q (phys w hh))) z else 0

include al hi hj in
lemma ordered (hh : 0<h) {G : Weight n} (r : Fin n) (hg : acceptable (phys w hh) G) :
    (∑ x : Tag, against (phys w hh) (Tilt.tilt (e/h) G) r
      (clean (phys w hh) p (K 0) (K 1) q x)) =
    against (phys w hh) (Tilt.tilt (e/h) G) r (Trace.residual p hi hj q (phys w hh)) -
      ∑ u, flux p K hj w.a q u * Switch.signed (phys w hh) (e/h) (index p.m (!u)) G r := by
  have a := Common.regular _ (e/h) hg
  rw [Trace.distribute _ p hi hj q r a al,Trace.emit _ p r _ a]
  rfl

include al hk hl
lemma tag (hh : 0<h) (z : Tag) :
    Tilt.arm w p q (K 0) (K 1) e (K 2) (K 3) z h =
      Tilt.sumEnd p q (Mean.up h (K 2)) (Mean.up h (K 3))
        (fun _ G r => against (phys w hh) (Tilt.tilt (e/h) G) r
          (Trace.residual p hi hj q (phys w hh))) z -
      ∑ u, flux p K hj w.a q u * Tilt.sumEnd p q (Mean.up h (K 2)) (Mean.up h (K 3))
        (fun _ => Switch.signed (phys w hh) (e/h) (index p.m (!u))) z := by
  rcases z with x|⟨_|_,y⟩ <;> simp only [Tilt.arm,Tilt.sumEnd,Tilt.ordered,dite_eq_left hh]
  · exact ordered w p q K hi hj al hh 0 (direct_reg _ _ _ _ _ _)
  · exact ordered w p q K hi hj al hh 0 (mix_reg _ _ _ _ (Mean.pos hh hl) _ _)
  · exact ordered w p q K hi hj al hh 0 (mix_reg _ _ _ _ (Mean.pos hh hk) _ _)

theorem split (hh : 0<h) :
    Tilt.integralSum p K w e h = remaining w p K hi hj e h - contact w p K hj e h := by
  simp only [Tilt.integralSum,tag w p _ K hi hj hk hl al hh,remaining,contact,pair,dite_eq_left hh,
    Switch.fold,Bool.not_not,Finset.mul_sum,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem decompose (hh : 0<h) :
    Join.integral w p K e h = pair w p K e h (finite p K) - contact w p K hj e h +
      remaining w p K hi hj e h := by
  rw [original w p K hk hl hj al hh,split w p K hi hj hk hl al hh]
  abel

end MWZ.Wedge
