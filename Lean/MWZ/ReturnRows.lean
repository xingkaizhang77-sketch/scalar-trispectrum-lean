module
public import MWZ.ReturnAnchor
/-! Identify the affine data of a subtracted surface on every nondegenerate real window. The counterterm is the one already used by Branch.subterm. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split

variable (p : Model) (j : Vec) (a : Bool) (v : ℝ)

def pole (t : ℝ) := Fields.scaleF p a * (Fields.L p v * extNorm (mag j)^2 * Flux.oscill (-p.l) v t)

def row (t : ℝ) (X : Data) :=
  Fields.scaleF p a * finalValue a p j v 0 t (anchor p j t - X) - pole p j a v t

def slope (t : ℝ) : Data →ₗ[ℂ] ℂ where
  toFun X := -(Fields.scaleF p a *
    (Switching.factor 0 v (LogPlane.edge t) * (2*I*p.Λ*LogPlane.lamp a j false (LogPlane.edge t) *
      Switching.combine p j v t X)))
  map_add' := by
    intro X Y
    simp only [Switching.combine,Pi.add_apply]
    ring
  map_smul' := by
    intro r X
    simp only [Switching.combine,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem affine (t : ℝ) (X : Data) :
    row p j a v t 0 + slope p j a v t X = row p j a v t X := by
  simp only [row,finalValue,slope,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,
    Switching.combine,Pi.sub_apply]
  ring

variable {j v} (hj : 0<mag j) (hv : v^2=p.m^2)

include hj hv in
theorem real_row (w : Cutoffs) (lt : w.a<w.b) :
    row p j a v w.b (anchor p j w.a) =
      Fields.scaleF p a * Fields.surface p hj w a v w.b - Branch.subterm p j false a v w := by
  have h := at_end (straight w) a p j v lt.le rfl 0 0
  rw [surface_real p a hj _ _ lt ⟨lt.le,le_rfl⟩,ofReal_zero,zero_mul,exp_zero,one_mul] at h
  rw [row,h,← Fields.counter p hv]
  congr 2
  apply congrArg (finalValue a p j v 0 w.b)
  funext b y
  exact (eval_end p j b y (straight w) lt.le).symm

include hj hv in
theorem late_row {r : ℝ} (hr : r<0) :
    Tendsto (fun t => row p j a v t (anchor p j r)) future
      (𝓝 (Fields.scaleF p a * (2*I*p.Λ *
        (Flux.value p hj false true r v + Flux.value p hj false false r v)))) := by
  let U := Dyson.leg (mag j) a
  let N := extNorm (mag j)
  have z : Jet U.f U.v N := light_jet _ _ _ (Dyson.branch_sq a)
  have d := Flux.decay ((z.prod z).value.sub (z.value.const_mul_left (2*N))) (-p.l) v
  have u := ((((Fields.residue_end p hj true hr hv a).add
    (Fields.residue_end p hj false hr hv a)).const_mul (2*I*p.Λ)).sub
    (d.const_mul (Fields.L p v))).const_mul (Fields.scaleF p a)
  rw [mul_zero,sub_zero] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with t ht hrt
  have ht' := mem_Iio.mp ht
  refine Eq.trans ?_ (real_row p a hj hv (restrictTo r t hr ht') (mem_Ioi.mp hrt)).symm
  simp only [dite_eq_left ht']
  rw [← Fields.counter p hv, ← show Fields.scaleF p a = Moving.phase a/(p.Λ:ℂ)^2 from rfl, ← mul_sub]
  change _ = Fields.scaleF p a * (Fields.surface _ _ _ _ _ t - _ * Flux.oscill _ _ t)
  rw [Fields.surface_eq p hj _ a v ht']
  simp only [U,N,Pi.mul_apply]
  ring
end MWZ.Return
