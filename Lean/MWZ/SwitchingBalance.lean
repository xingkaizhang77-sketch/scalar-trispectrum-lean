module
public import MWZ.SwitchingContact
/-! Branchwise integral identity on the chosen time path. No endpoint condition is assumed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (v : ℝ)
def change (j : Vec) (g : Path w) (e d : ℝ) :=
  trace g a (difference p a v e j (wave g p j d a))
def surface (j : Vec) (g : Path w) (e d t : ℝ) :=
  boundary p a v e j (wave g p j d a) (g.z a t)
def defect (j : Vec) (g : Path w) (e d : ℝ) :=
  change p a v j g e d - (surface p a v j g e d w.b - surface p a v j g e d w.a)

variable {v : ℝ} (hj : 0<mag j) (hv : v^2=p.m^2)
include hj hv in
theorem balance (g : Path w) (hw : w.a≤w.b) (e d : ℝ) :
    defect p a v j g e d = -(trace g a (mismatch p a v e d j) + correction p a v j g e d) := by
  let G := wave g p j d a
  let T := boundary p a v e j G
  let F := difference p a v e j G
  let L := mismatch p a v e d j
  let H := density p a j e v G
  have u := wave_diff g p j d a
  have r := u.deriv
  have c : Differentiable ℂ (cover e v) := fun z => (cover_der e v z).differentiableAt
  have b : Differentiable ℂ (factor e v) := fun z => (factor_der v e z).differentiableAt
  have E : Differentiable ℂ eta := fun z => (Complex.hasDerivAt_exp z).neg.differentiableAt
  have l := light_diff a j false
  have h := light_diff a j true
  have f : Differentiable ℂ F := by
    unfold F difference G Fields.diff Fields.orig Fields.rot Fields.shift Fields.slope Fields.pair
    fun_prop
  have s : Differentiable ℂ L := by
    unfold L mismatch Fields.drive; fun_prop
  have y : Differentiable ℂ H := by
    unfold H density G Fields.P; fun_prop
  have I : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  have M := g.regular a f I
  have N := g.regular a s I
  have R := (g.regular a y I).const_mul (e:ℂ)
  have Q : (∫ x in w.a..w.b, (g.d a x * F (g.z a x) + g.d a x * L (g.z a x)) +
      e * (g.d a x * H (g.z a x))) = T (g.z a w.b) - T (g.z a w.a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => T (g.z a x)) _ ((M.add N).add R)
    intro x hx
    have t : HasDerivAt T (F (g.z a x)+L (g.z a x)+e*H (g.z a x)) (g.z a x) :=
      boundary_der p a e d hj hv g _
    apply (t.comp x (g.der a x (I hx))).congr_deriv
    ring
  rw [intervalIntegral.integral_add (M.add N) R,intervalIntegral.integral_add M N,
    intervalIntegral.integral_const_mul] at Q
  change trace g a F - (T (g.z a w.b)-T (g.z a w.a)) = -(trace g a L + e*trace g a H)
  rw [← Q]
  unfold trace
  ring

variable (h : Allowed θ φ)
include h hj hv in
theorem estimate (B : ℝ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ (w : Cutoffs), w.b=B → w.a≤w.b → ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d →
      ‖defect p a v j (curve w θ φ) e d‖ ≤ e*C+d*D := by
  obtain ⟨C,c,u⟩ := uniform p a v h hj B
  obtain ⟨D,l,r⟩ := uniform_source h a p hj v B
  refine ⟨C,D,c,l,fun w hw le e he d hd => ?_⟩
  rw [balance p a hj hv _ le,norm_neg,add_comm (e*C)]
  exact (norm_add_le _ _).trans (add_le_add (r w hw le e he d hd) (u w hw le e he d hd))

include h hj hv in
theorem remove {ι : Type*} {l : Filter ι} (B : ℝ) (W : ι → Cutoffs) (E D : ι → ℝ)
    (hW : ∀ᶠ i in l, (W i).b=B ∧ (W i).a≤(W i).b)
    (hE : Tendsto E l (𝓝[≥] (0:ℝ))) (hD : Tendsto D l (𝓝[≥] (0:ℝ))) :
    Tendsto (fun i => defect p a v j (curve (W i) θ φ) (E i) (D i)) l (𝓝 0) := by
  obtain ⟨C,L,_,_,s⟩ := estimate p a hj hv h B
  have x := tendsto_nhdsWithin_iff.mp hE
  have y := tendsto_nhdsWithin_iff.mp hD
  apply squeeze_zero_norm' _ (by simpa using (x.1.mul_const C).add (y.1.mul_const L) :
    Tendsto (fun i => E i*C+D i*L) l (𝓝 0))
  filter_upwards [hW,x.2,y.2,x.1.eventually (gt_mem_nhds zero_lt_one)] with i hw he hd hi
  exact s (W i) hw.1 hw.2 _ ⟨he,le_of_lt hi⟩ _ hd
end MWZ.Switching
