module
public import MWZ.EndMix
/-! The tree-level contact with its own endpoint power subtracted.
The derivative contraction is a separate integral. The tilt acts on
the polynomial as well as the phase, in the dimensionless hard time. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Moving
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
    (hz : k+l=0) (q a : Bool) (v : ℝ)
def subterm (l : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  Moving.phase a * plainCoef p * ct (mag l) (freq p q+v) w
def three (k l : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) :=
  triplet w p k l q a v + subterm p l q a v w
def via (l : Vec) (q a : Bool) (v : ℝ) (X Y : ℂ) :=
  Moving.phase a * (plainCoef p * (size (mag l) (freq p q+v) * X) +
    gradCoef p q * (size (mag l) (freq p q+v)*Y))
def tilted (l : Vec) (q a : Bool) (v : ℝ) : InIn.Reg :=
  let z := Moving.phase a
  let w := freq p q+v
  fun e x => via p l q a v (InIn.hard w InIn.leg z e x) (InIn.derivative w z e x)
def fixed (l : Vec) (q a : Bool) (v : ℝ) :=
  let z := Moving.phase a
  let w := freq p q+v
  via p l q a v (InIn.value w (1/4) 0 z) (InIn.dv w z)

theorem direct_tilt (l : Vec) : Evaluates (tilted p l q a v) (fixed p l q a v) := by
  have j : (Moving.phase a).re=0 := by cases a <;> simp [Moving.phase,MWZ.sign]
  have i : (Moving.phase a).im≠0 := by cases a <;> simp [Moving.phase,MWZ.sign]
  let w := freq p q+v
  let e := size (mag l) w
  have b := (InIn.evaluate w InIn.leg (1/4) 0 _ j i (by intro; unfold InIn.leg;ring)).scale e
  have d := (InIn.diff_eval w _ j i).scale e
  exact ((b.scale (plainCoef p)).add (d.scale (gradCoef p q))).scale (Moving.phase a)

include hl eq hz in
theorem direct_sample : Reads (three p k l q a v) (fixed p l q a v) := by
  have h := (((read_contact p (mag l) q a v hl).scale (plainCoef p)).add
    ((read_grad p (mag l) q a v hl).scale (gradCoef p q))).scale (Moving.phase a)
  have n : Moving.phase a ^ 2 = -1 := by cases a <;> simp [Moving.phase,MWZ.sign]
  have f : scalar k l = -mag l^2 := by
    rw [eq_neg_of_add_eq_zero_left hz,mag_square];simp [scalar,Finset.sum_neg_distrib]
  rw [fixed]
  rw [dv_eq _ _ n,via,← mul_assoc (Moving.size _ _) (InIn.factor _),mul_comm (Moving.size _ _) (InIn.factor _),
    mul_assoc (InIn.factor _)]
  apply reads_window h
  intro w hw
  rw [three,direct_three w p hw hl eq]
  simp only [gradient,f,Moving.grad,Dyson.leg,Bulk.external,light,ofReal_neg,ofReal_pow,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,subterm,Moving.phase]
  ring

def directValue (l : Vec) (q a : Bool) (v t : ℝ) :=
  limUnder pos0 (tilted p l q a v (t⁻¹/2))

theorem direct_value (l : Vec) : Tendsto (directValue p l q a v) atTop
    (𝓝 (fixed p l q a v)) := by
  obtain ⟨_,g,u⟩ := direct_tilt p q a v l
  apply (u.comp half_inv).congr'
  filter_upwards [half_inv.eventually self_mem_nhdsWithin] with t ht
  exact (g _ ht).limUnder_eq.symm
end MWZ.Branch
