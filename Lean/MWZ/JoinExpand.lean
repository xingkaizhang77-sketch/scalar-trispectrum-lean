module
public import MWZ.JoinExact
/-! Local asymptotics with one shared time window. No frequency,
sign or phase is eliminated by taking an absolute value. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
def coeff (K : Mom) (e : ℝ) :=
  earlier p q u (K 0) (K 1) w.a * right w p q u e (K 2) (K 3)

def profile (K : Mom) (e h : ℝ) :=
  ∑ q : Bool, ∑ u : Bool, Spectrum.wave p q u h * coeff w p q u K e

include H in
lemma mode (hl : 0<p.l) (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => (if hh : 0<h then packet p u (Common.actual p (K 0) (K 1) q (phys w hh)) *
       Switch.fold (phys w hh) p (e/h) (Mean.up h (K 2)) (Mean.up h (K 3)) (!q) (!u) /
         (h:ℂ)^(9/2:ℂ) else 0) - Spectrum.wave p q u h * coeff w p q u K e)
      pos0 (𝓝 0) := by
  intro K
  have t := ((earlier_limit w p q u (Trace.pos H 1) (Trace.aligned H).1.1 (Surface.early H) hl).mul
    (right_limit w p q u (Trace.pos H 2) (Trace.pos H 3) he)).sub_const (coeff w p q u K e)
  rw [show earlier p q u (K 0) (K 1) w.a * right w p q u e (K 2) (K 3) =
      coeff w p q u K e from rfl,sub_self] at t
  have z := t.norm
  rw [norm_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [self_mem_nhdsWithin] with h hh
  have r := mem_Ioi.mp hh
  have a := nz p q u r
  unfold normPhase at a
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp a
  simp only [dite_eq_left r]
  conv_rhs =>
    rw [← one_mul ‖_‖,← Spectrum.unit p q u r,← norm_mul]
  apply le_of_eq
  congr 1
  unfold normPhase
  dsimp only [K]
  field_simp

include H in
theorem expand (hl : 0<p.l) (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => (integral w p K e h - (h:ℂ)^3 * Tilt.leading p K w e) /
      (h:ℂ)^(9/2:ℂ) - profile w p K e h) pos0 (𝓝 0) := by
  intro K
  have t := (tendsto_finsetSum Finset.univ fun b _ =>
    tendsto_finsetSum Finset.univ fun z _ => mode w p b z H hl he).add
      (Common.tail_order p H w he)
  simp only [Finset.sum_const_zero,add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have r := mem_Ioi.mp hh
  rw [regroup w p K (Trace.pos H 2) (Trace.pos H 3) r]
  simp only [profile,adjusted,part,dite_eq_left r,Finset.sum_sub_distrib,← Finset.sum_div,
    sub_div,add_div,K]
  abel
end MWZ.Join
