module
public import MWZ.FieldKernel
/-! The endpoint of the nonlinear change of variables, with the mixed
propagator evaluated on the very same cutoff as the upper surface. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

open MWZ.Flux
variable {j : Vec} (hj : 0<mag j) (y : Bool) {a v : ℝ}
def lightFlux (U : Leg) (z : ℂ) (G V : Wave) :=
  flux z (Bulk.power z) U.f (fun _ => 0) G V

def residue (w : Cutoffs) (b : Bool) (v t : ℝ) :=
  let T := hard w p hj false y b
  let L := field p false y (mag j)
  let U := Dyson.leg (mag j) b
  lightFlux U (Δ v) T.f T.v t - lightFlux U (Δ v) L.f L.v t

lemma residue_end (ha : a < 0) (hv : v^2=p.m^2) (b : Bool) :
    Tendsto (fun t => if h : t < 0 then residue p hj y (restrictTo a t ha h) b v t else 0)
      future (𝓝 (value p hj false y a v)) := by
  let H := vacuumAt p hj
  let F := Split.source p (mag j) false y
  let U := Dyson.leg (mag j) b
  have r : Jet U.f U.v (extNorm (mag j)) := light_jet _ _ _ (Dyson.branch_sq b)
  have s : Jet U.f (fun _ => 0) (extNorm (mag j)) := ⟨r.value,by apply Asymptotics.IsBigO.of_bound 0; filter_upwards with x; simp [Bulk.logDeriv],r.cont⟩
  have z := finite_value (field p false y (mag j)) hj (Action.mu_pos p.principal).ne' ha hv
    (regular p _ false y true) (regular p _ false y false)
    (quad_source p false y _ true) (quad_source p false y _ false) s
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  let w := restrictTo a t ha ht
  have u := glue (w.window 0 p.m) H.kernel _ _
    (regular p (mag j) false y true) (regular p (mag j) false y false)
  have E : (hard w p hj false y b).f t =
      junction H.kernel (F true) (F false) a H.kernel.u H.kernel.v t := by
    cases b
    · exact u.2.1.trans u.1
    · exact u.1
  have D : (hard w p hj false y b).v t =
      junction H.kernel (F true) (F false) a H.kernel.du H.kernel.dv t := by
    cases b
    · exact u.2.2.2.trans u.2.2.1
    · exact u.2.2.1
  rw [dite_eq_left (mem_Iio.mp ht)]
  simp only [residue,Flux.observed,lightFlux,flux,← show w = restrictTo a t ha ht from rfl,E,D]
  rfl

def surface (w : Cutoffs) (b : Bool) (v t : ℝ) :=
  let U := Dyson.leg (mag j) b
  let G := hard w p hj false false b
  let Z := hard w p hj false true b
  primitive p (Δ v) U (G.f + Z.f) (G.v + Z.v) t

lemma local_weight (N : ℂ) :
    SoftRetarded.weight (-p.l) p.m (Flux.base p false false) N = I*p.BG*N/(p.Λ:ℂ) := by
  simp [Flux.base,srcCoef,Window.charge,SoftRetarded.weight,Model.BG,χ]
  ring

def L (v : ℝ) := p.BG*(Δ v+ix p.l)
lemma local_part (k : ℝ) (b : Bool) (v : ℝ) {t : ℝ} (ht : t < 0) :
    let U := Dyson.leg k b
    let D := field p false false k
    let E := field p false true k
    2*I*p.Λ*(lightFlux U (Δ v) D.f D.v t + lightFlux U (Δ v) E.f E.v t) =
      L p v * (2 * extNorm k * U.f t) * oscill (-p.l) v t := by
  have n := ofReal_ne_zero.mpr ht.ne
  have a := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [field,lightFlux,flux,SoftRetarded.particular,SoftRetarded.localTerm,
    Split.freq,Bool.false_eq_true,ite_false,osc_eq _ _ ht,local_weight]
  have e : SoftRetarded.weight (-p.l) p.m (Flux.base p false true) (extNorm k) = 0 := by
    simp [SoftRetarded.weight,Flux.base]
  rw [e]
  simp only [L,ix,ofReal_neg]
  field_simp
  ring_nf
  simp only [show I^3 = -I by rw [pow_succ,I_sq]; ring,I_sq]
  ring

lemma surface_eq (w : Cutoffs) (b : Bool) (v : ℝ) {t : ℝ} (ht : t < 0) :
    surface p hj w b v t - L p v * extNorm (mag j)^2 * oscill (-p.l) v t =
    2*I*p.Λ*(residue p hj true w b v t + residue p hj false w b v t) -
    L p v*((Dyson.leg (mag j) b).f t - extNorm (mag j))^2*oscill (-p.l) v t := by
  have n := ofReal_ne_zero.mpr ht.ne
  unfold residue
  dsimp only
  rw [sub_add_sub_comm,mul_sub,add_comm (lightFlux _ _ (field p false true _).f _ _),local_part p _ _ _ ht]
  simp only [L,lightFlux,surface,primitive,P,flux,X,Pi.add_apply,osc_eq _ _ ht,ix,ofReal_neg]
  field_simp
  ring
end MWZ.Fields
