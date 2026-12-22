module
public import MWZ.JoinPacket
/-! Assemble the unmodified local term and the commutator before
taking any limit. The direct power added to one is removed from the
other at the exact same endpoint and switching parameter. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

def orderedAt (i j : Vec) (e : ℝ) (G : Weight n) (r : Fin n) :=
  ∑ x : Tag, against w (Tilt.tilt e G) r (inside w p i j q x)

def orderedSum (K : Mom) (e h : ℝ) :=
  if hh : 0<h then
    ∑ q : Bool, ∑ z : Tag, Tilt.sumEnd p q (Mean.up h (K 2)) (Mean.up h (K 3))
      (fun _ => orderedAt (phys w hh) p q (K 0) (K 1) (e/h)) z else 0

def part (K : Mom) (e h : ℝ) (X : Bool → Cutoffs → Block) :=
  if hh : 0<h then
    ∑ q : Bool, ∑ u : Bool, packet p u (X q (phys w hh)) *
      Switch.fold (phys w hh) p (e/h) (Mean.up h (K 2)) (Mean.up h (K 3)) (!q) (!u)
  else 0

def integral (K : Mom) (e h : ℝ) :=
  part w p K e h (fun b W => rawAt W p (K 0) (K 1) b) + orderedSum w p K e h

def adjusted (K : Mom) (e h : ℝ) :=
  part w p K e h (Common.actual p (K 0) (K 1))

lemma transfer (i j : Vec) {G : Weight n} (r : Fin n) (hg : acceptable w G) :
    orderedAt w p q i j e G r = Common.insideOnly w p q i j (Tilt.tilt e G) r +
      ∑ u : Bool, (deltaWeight p.m 1 u u * Common.ctOnly p j q w true (index p.m u)) *
        Switch.signed w e (index p.m (!u)) G r := by
  rw [Common.insideOnly,Trace.emit w p r _ (Common.regular w e hg)]
  exact (sub_add_cancel _ _).symm

lemma exchange (i j : Vec) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) (z : Tag) :
    Tilt.sumEnd p q k l (fun _ => orderedAt w p q i j e) z =
      Tilt.sumEnd p q k l (fun _ G r => Common.insideOnly w p q i j (Tilt.tilt e G) r) z +
      ∑ u : Bool, (deltaWeight p.m 1 u u * Common.ctOnly p j q w true (index p.m u)) *
        Tilt.sumEnd p q k l (fun _ => Switch.signed w e (index p.m (!u))) z := by
  rcases z with x|⟨_|_,y⟩
  · exact transfer w p q i j 0 (direct_reg _ p _ _ _ _)
  · exact transfer w p q i j 0 (mix_reg _ p _ _ hl _ _)
  · exact transfer w p q i j 0 (mix_reg _ p _ _ hk _ _)

lemma regroup (K : Mom) (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (hh : 0<h) :
    integral w p K e h = adjusted w p K e h + Common.timeIntegral w p K e h := by
  simp only [integral,part,orderedSum,adjusted,Common.timeIntegral,Common.lateSide,dite_eq_left hh,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [exchange _ _ _ _ _ (Mean.pos hh hk) (Mean.pos hh hl),Finset.sum_add_distrib,
    combine,add_mul,Switch.fold,Bool.not_not]
  have t (f : Tag → Bool → ℂ) : (∑ z, ∑ c, f z c) = ∑ c, ∑ z, f z c := Finset.sum_comm
  rw [t]
  simp only [← Finset.mul_sum]
  abel
end MWZ.Join
