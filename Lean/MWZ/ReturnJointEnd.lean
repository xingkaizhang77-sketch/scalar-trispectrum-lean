module
public import MWZ.ReturnLower
public import MWZ.ReturnReadout
/-! Independent endpoints on the fixed BD tilt, with neither auxiliary switch. Restore the two branch weights only after evaluating each finite part. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} 
  (hp : Tendsto (fun i => (W i).a) l atBot)
  (ht : Tendsto (fun i => (W i).b) l future)
  (hθ : θ ∈ Ioc (0:ℝ) 1)

variable (p : Model) (a : Bool) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2) (hl : 0<p.l)

def sample (p : Model) (j : Vec) (θ : ℝ) (w : Cutoffs) : Block := fun a v =>
  Fields.scaleF p a * Switching.change p a v j (Sector.ray w θ) 0 0 -
    Branch.subterm p j false a v w

include hp ht hθ hj hl
include hv in
theorem joint :
    Tendsto (fun i => sample p j θ (W i) a v) l (𝓝 (Fields.extra p (mag j) a v)) := by
  have z := (upper (R:=fun _ => θ) p a hj hv hp ht
    (Eventually.of_forall (fun _ => ⟨hθ.1.le,hθ.2⟩)) hl).sub
    ((lower hp ht hθ p a hj v).const_mul (Fields.scaleF p a))
  rw [mul_zero,sub_zero] at z
  apply z.congr'
  filter_upwards [valid hp ht] with i hi
  have eq := Switching.balance p a hj hv (Sector.ray (W i) θ) hi.le 0 0
  simp [Switching.defect,Switching.correction,Switching.mismatch,Switching.trace] at eq
  unfold sample
  rw [sub_eq_zero.mp eq]
  ring

theorem joint_equal (u : Bool) :
    Tendsto (fun i => Moving.sumAt (index p.m u) (sample p j θ (W i))) l (𝓝 0) := by
  have f := (joint hp ht hθ p true hj (Flux.index_sq u p) hl).add
    (joint hp ht hθ p false hj (Flux.index_sq u p) hl)
  rw [Fields.flip,add_neg_cancel] at f
  exact f

theorem joint_unequal (u : Bool) :
    Tendsto (fun i => Join.packet p u (sample p j θ (W i))) l
      (𝓝 (Fields.shiftAt p (mag j) (index p.m u))) := by
  rw [← packet_value p u]
  simp only [Join.packet,Fintype.sum_bool]
  exact ((joint hp ht hθ p (!true) hj (Flux.index_sq u p) hl).const_mul _).add
    ((joint hp ht hθ p (!false) hj (Flux.index_sq u p) hl).const_mul _)

omit hj in
theorem joint_read (K : Mom) (h1 : 0<mag (K 1)) (u : Bool) (S : Schedule) :
    Tendsto (fun i => Join.packet p u (sample p (K 1) θ (W i)) * later p K u) l
      (𝓝 (measured p S K u)) := by
  rw [match_change p S K u h1 hl]
  exact (joint_unequal hp ht hθ p h1 hl u).mul_const _
end MWZ.Return
