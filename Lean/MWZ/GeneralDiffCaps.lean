module
public import MWZ.GeneralDiffLamp
/-! The same strictly positive margin d θ / 48 works even at the
central vertex, where the second heavy line has a different length. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

variable (M : ℕ) {d D θ A : ℝ} (h : Allowed θ θ) (hd : 0<d) (hA : 0≤A)
  (p : Model) (a q : Bool) {i j : ℕ}
section
include h hd hA

lemma pairCap (hi : i<4) (hj : j<4) (x : Option Bool) :
    Tight M d D θ a (fun K => LogPlane.pair p a 0 q (K i) (K j) x)
      (fun _ b => budget b θ A (d/4)) := by
  apply tight M a (pair h hd a hi hj p q x) (charge _ hA)
    (show 0<d*θ/48 from by have := h.pos; positivity)
  intro K b
  unfold Pure.energy
  linarith [mul_le_mul_of_nonneg_right (b.1 _ hi).1 h.pos.le,
    mul_le_mul_of_nonneg_right (b.1 _ hj).1 h.pos.le,mul_pos hd h.pos]

lemma midCap (hi : i<4) (gj : ∀ K, Config d D K → mag (K j) ≤ mag (K i)+d/24) :
    Tight M d D θ a (fun K => LogPlane.center p a 0 (K i))
      (fun K b z => budget b θ A (d/4) z * budget b θ A (mag (K j)) z) := by
  have z := (charge (d:=d) (D:=D) (θ:=θ) (fun _ => d/4) hA).mul
    (charge (θ:=θ) (fun K => mag (K j)) hA)
  simp only [← ofReal_mul] at z
  apply tight M a (center h hd a hi p) z
    (show 0<d*θ/48 from by have := h.pos; positivity)
  intro K b
  unfold Pure.energy
  linarith [mul_le_mul_of_nonneg_right (b.1 _ hi).1 h.pos.le,
    mul_le_mul_of_nonneg_right (gj K b) h.pos.le]

lemma lastCap (hi : i<4) (x : Bool) :
    Tight M d D θ a (fun K => LogPlane.mix p a 0 q (K i) x)
      (fun K b => budget b θ A (mag (K i))) := by
  apply tight M a (mix h hd a hi p q x) (charge _ hA)
    (show 0<d*θ/48 from by have := h.pos; positivity)
  intro K b
  unfold Pure.energy
  linarith [mul_le_mul_of_nonneg_right (b.1 _ hi).1 h.pos.le,mul_pos hd h.pos]

end
include h in
lemma pairProfile {w : Cutoffs} {t : ℝ} (ht : t≤w.b) (i j : Vec) (x : Option Bool) :
    Profile M (fun e => node (ray w θ) a (LogPlane.pair p a e q i j x) t)
      (ExchangeDiff.cost M w θ a (LogPlane.pair p a 0 q i j x) t) := by
  apply exponential M h a ht (F:=fun z => LogPlane.pair p a z q i j x)
  · intro z v
    simp only [LogPlane.pair,volumeTerm,ofReal_zero,zero_mul,exp_zero]
    ring
  exact fun _ => le_rfl

end MWZ.GeneralDiff
