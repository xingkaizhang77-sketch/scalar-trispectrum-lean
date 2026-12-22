module
public import MWZ.FieldFuture
/-! The polynomial cutoff term equals the existing direct counterterm.
After removing it the two endpoints of the field change are inequivalent. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

open MWZ.Probe
variable {j : Vec} (hj : 0<mag j) {v : ℝ}
lemma counter (hv : v^2=p.m^2) (b : Bool) (w : Cutoffs) :
    Moving.phase b/(p.Λ:ℂ)^2 * (L p v * extNorm (mag j)^2 * Flux.oscill (-p.l) v w.b) =
      Branch.subterm p j false b v w := by
  have q := s_ne (-p.l+v)
  have r : L p v * Clock.s (-p.l+v) = -p.α := by
    rw [← alpha_eq p (Δ v) (mass p hv)]
    simp only [L,Clock.s,Δ,ix,ofReal_add,ofReal_neg]
    ring_nf
    simp only [I_sq]
    ring
  simp only [Branch.subterm,plainCoef,ct,Flux.oscill,Split.freq,Bool.false_eq_true,ite_false]
  rw [show L p v = -(p.α:ℂ) / Clock.s (-p.l+v) from (eq_div_iff q).mpr r]
  ring

def scaleF (p : Model) (b : Bool) := Moving.phase b/(p.Λ:ℂ)^2
def extra (p : Model) (k : ℝ) : Block := fun b v =>
  scaleF p b * (2*I*p.Λ * Flux.final p k false v)

theorem upper (hl : 0 < p.l) (hv : v^2=p.m^2) (b : Bool) :
    Join.First (fun w => scaleF p b * surface p hj w b v w.b - Branch.subterm p j false b v w)
      (extra p (mag j) b v) := by
  have u := ((Mean.source p hj false true v).add (Mean.source p hj false false v)).read
    (Flux.eval v p hj false hl)
  refine Join.make (f := fun a => scaleF p b * (2*I*p.Λ *
    (Flux.value p hj false true a v + Flux.value p hj false false a v))) ?_
    ((u.scale _).scale _)
  intro a ha
  let U := Dyson.leg (mag j) b
  let N := extNorm (mag j)
  have r : Jet U.f U.v N := light_jet _ _ _ (Dyson.branch_sq b)
  have d := Flux.decay ((r.prod r).value.sub (r.value.const_mul_left (2*N))) (-p.l) v
  have z := ((((residue_end p hj true ha hv b).add (residue_end p hj false ha hv b)).const_mul
    (2*I*p.Λ)).sub (d.const_mul (L p v))).const_mul (scaleF p b)
  rw [mul_zero,sub_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := mem_Iio.mp hx
  simp only [Join.closing,dite_eq_left (show a<0 ∧ x<0 from ⟨ha,hx⟩),dite_eq_left hx']
  rw [← counter p hv,← show scaleF p b = Moving.phase b/(p.Λ:ℂ)^2 from rfl,← mul_sub]
  change _ = scaleF p b * (surface _ _ _ _ _ x - _ * Flux.oscill _ _ x)
  rw [surface_eq p hj _ b v hx']
  simp only [U,N,Pi.mul_apply]
  ring
end MWZ.Fields
