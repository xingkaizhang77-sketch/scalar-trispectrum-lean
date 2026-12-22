module
public import MWZ.ReturnRows
public import MWZ.ReturnClosed
public import MWZ.FieldPacket
/-! Limit of the upper BD surface after subtracting the paper counterterm. No estimate uniform in the final time is assumed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


variable (p : Model) (a : Bool) (w : Cutoffs) (h : Allowed θ θ) (hj : 0<mag j)
    {v : ℝ} (hv : v^2=p.m^2) (hl : 0<p.l)

include h hj hv hl in
theorem finite :
    Tendsto (fun t => row p j a v t (anchor p j w.b - full p j w θ)) future
      (𝓝 (Fields.extra p (mag j) a v)) := by
  let A := slope p j a v
  let d := fun t => row p j a v t 0
  have q := ((Flux.eval v p hj false hl).const_mul (2*I*p.Λ)).const_mul (Fields.scaleF p a)
  have z := exchange future A d (real_past p w h hj) q (by
    filter_upwards [eventually_lt_atBot (0:ℝ)] with r hr
    apply (late_row p a hj hv hr).congr'
    exact .of_forall fun t => (affine p j a v t (anchor p j r)).symm)
  apply z.congr'
  exact .of_forall fun t => affine p j a v t _

def value (p : Model) (a : Bool) (v : ℝ) (j : Vec) (w : Cutoffs) (θ : ℝ) :=
  Fields.scaleF p a * finalValue a p j v 0 w.b (full p j w θ) -
    Branch.subterm p j false a v w

include h hj hv in
lemma reanchor (w' : Cutoffs) {φ : ℝ} (g : Allowed φ φ) :
    value p a v j w' φ = row p j a v w'.b (anchor p j w.b - full p j w θ) := by
  rw [row, endpoint p w h hj w' g, value,← Fields.counter p hv]
  rfl

include hj hv hl in
theorem late_bd {ι : Type} {l : Filter ι} [l.NeBot] {W : ι → Cutoffs} {R : ι → ℝ}
    (ht : Tendsto (fun i => (W i).b) l future)
    (hr : ∀ᶠ i in l, Allowed (R i) (R i)) :
    Tendsto (fun i => value p a v j (W i) (R i)) l (𝓝 (Fields.extra p (mag j) a v)) := by
  obtain ⟨i,hi⟩ := hr.exists
  apply ((finite p a (W i) hi hj hv hl).comp ht).congr'
  filter_upwards [hr] with r r'
  exact (reanchor p a (W i) hi hj hv (W r) r').symm
end MWZ.Return
