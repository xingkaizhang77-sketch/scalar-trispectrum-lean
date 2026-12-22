module
public import MWZ.JoinRead
/-! Restore the powers of the physical hard scales. Compare to the
whole signed local expression, including the sine terms. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open Clock.Paper

lemma size_scale {r : ℝ} (hr : 0<r) (hh : 0<h) (v : ℝ) :
    Moving.size (r/h) v = (h:ℂ)^(9/2:ℂ) * (h:ℂ)^ix v * Moving.size r v := by
  have a : extNorm (r/h) = (h:ℂ)^3 * extNorm r := by
    rw [extNorm,extNorm,ofReal_div];field_simp
  have b : (h:ℂ)^(9/2:ℂ) * (h:ℂ)^ix v = (h:ℂ)^6 * (h:ℂ)^s v := by
    have c := ofReal_ne_zero.mpr hh.ne'
    rw [← cpow_natCast,← cpow_add _ _ c,← cpow_add _ _ c]
    congr 1
    unfold s
    push_cast
    ring
  have c : (2:ℂ) * ↑(r/h) = ↑(2*r:ℝ) / (h:ℂ) := by push_cast;ring
  rw [Moving.size,a,b,c,div_cpow_ofReal_nonneg (by positivity) hh.le,cpow_neg (h:ℂ),
    div_inv_eq_mul,Moving.size,ofReal_mul,ofReal_ofNat]
  ring

lemma lift_out {l : Vec} (hl : 0<mag l) (hh : 0<h) (b : Bool) :
    out p (Mean.up h l) (!q) b (index p.m (!u)) =
      normPhase p q u h * out p l (!q) b (index p.m (!u)) := by
  simp only [out,Mean.size hh,size_scale hl hh,normPhase,Spectrum.wave,Split.endpoint]
  ring

def sum (K : Mom) (h : ℝ) :=
  ∑ q : Bool, ∑ u : Bool, Spectrum.wave p q u h * answer p q u K

lemma restore (K : Mom) (hl : 0<mag (K 3)) (hh : 0<h) :
    (h:ℂ)^(9/2:ℂ) * sum p K h = Common.pairedAt p (K 1) (Mean.up h (K 3)) false := by
  simp only [sum,Common.pairedAt,products,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  unfold answer
  have t (v : ℝ) : sumAt v (Common.arm p (Mean.up h (K 3)) (!b)) =
      sumAt v (out p (Mean.up h (K 3)) (!b)) := by
    simp only [sumAt,Common.arm,Pi.sub_apply,Flux.neg]
    abel
  rw [t,sumAt,sumAt,lift_out p b z hl hh,lift_out p b z hl hh]
  unfold normPhase
  ring

theorem compare (K : Mom) (hj : 0<mag (K 1)) (hl : 0<mag (K 3)) (ha : p.α≠0)
    (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    (h:ℂ)^(9/2:ℂ) * sum p K h =
      Local.printedLocal p (mag (K 1)) (mag (K 3)/h) - (h:ℂ)^(9/2:ℂ) * released p K h := by
  have g := Common.evaluate p (Span.change K h) hj (Mean.pos hh hl)
  have m := Local.identify p (K 1) (Mean.up h (K 3)) hj (Mean.pos hh hl) ha
  rw [Mean.size hh,decide_eq_false (not_lt.mpr hr)] at m
  rw [restore p K hl hh,← m,← exact_scale p K hj hl hh]
  exact g
end MWZ.Join
