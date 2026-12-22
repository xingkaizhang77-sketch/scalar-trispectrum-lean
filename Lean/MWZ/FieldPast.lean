module
public import MWZ.FieldStart
import all Clock.ContactSurface
/-! Initial surface with a common cutoff on both vertices. The only
unestimated part has a factor 1-c. It is kept on the LEFT of the identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

open MWZ.Original.Bridge.Past Clock.Bulk.SK
variable {j : Vec} (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)

def remnant (y b : Bool) (w : Cutoffs) :=
  let V := asVacuum (vacuumAt p hj) hv
  (-(mag j:ℂ)^2)*extNorm (mag j) *
    (if b then front p false y v (mag j) (-1) V.v V.u V.du w
      else front p false y v (mag j) 1 V.u V.v V.dv w)

def start (y b : Bool) (v : ℝ) (w : Cutoffs) :=
  let G := hard w p hj false y b
  lightFlux (Dyson.leg (mag j) b) (Δ v) G.f G.v w.a

theorem early_leg (y b : Bool) :
    Join.First (fun w => start p hj y b v w - remnant p hj hv y b w) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := Moving.ne p hv
  have Z := Join.past_branch p hj false y hv b
  cases b
  · have a := (subtract p false y V.free V.posData V.negative V.negData hj
      (by norm_num) hn).scale (-(mag j:ℂ)^2*extNorm (mag j))
    have h := Z.add a
    rw [mul_zero,zero_add] at h
    apply h.change
    intro w _
    obtain ⟨_,_,d,_⟩ := start_data p hj false y hv w
    have n := ofReal_ne_zero.mpr w.ha.ne
    simp only [start,lightFlux,Split.boundary,flux,remnant,d,Bool.false_eq_true,ite_false]
    simp only [Dyson.leg,Dyson.branchSign,Bulk.external,light,plane,ite_false,Bool.false_eq_true,
      pulse,Initial.H,Bulk.power,neg_neg,ofReal_neg,ofReal_one,V]
    field_simp
    ring
  · have a := (subtract p false y V.negative V.negData V.free
      (by simpa using V.posData) hj (by norm_num) hn).scale (-(mag j:ℂ)^2*extNorm (mag j))
    have h := Z.add a
    rw [mul_zero,zero_add] at h
    apply h.change
    intro w _
    obtain ⟨d,_,_,_⟩ := start_data p hj false y hv w
    have n := ofReal_ne_zero.mpr w.ha.ne
    simp only [start,lightFlux,Split.boundary,flux,remnant,d,ite_true]
    simp only [Dyson.leg,Dyson.branchSign,Bulk.external,light,plane,ite_true,
      pulse,Initial.H,Bulk.power,neg_neg,ofReal_neg,ofReal_one,V]
    field_simp
    ring

def initial (b : Bool) (w : Cutoffs) :=
  2*I*p.Λ*(remnant p hj hv false b w + remnant p hj hv true b w)

theorem lower (b : Bool) :
    Join.First (fun w => surface p hj w b v w.a - initial p hj hv b w) 0 := by
  let U := Dyson.leg (mag j) b
  have h := light_data (mag j) (Dyson.branchSign b) (Dyson.branch_sq b)
  have k := past_zero (-p.l) v (add_pos hj hj) (Dyson.branch_sq b) (h.prod h).field
  have a := Join.only_past (f := fun t => SK.endpoint (-p.l) v ((U.f*U.f)) t) k
  have z := (((early_leg p hj hv false b).add (early_leg p hj hv true b)).scale
    (2*I*p.Λ)).sub (a.scale (L p v))
  simp only [add_zero,mul_zero,sub_zero] at z
  apply z.change
  intro w _
  have n := ofReal_ne_zero.mpr w.ha.ne
  simp only [start,surface,primitive,P,initial,lightFlux,flux,SK.endpoint,
    Pi.add_apply,Pi.mul_apply,X,ix,ofReal_neg,U,L]
  field_simp
  ring

lemma no_start (hc : p.c=1) (b : Bool) (w : Cutoffs) :
    initial p hj hv b w = 0 := by
  cases b <;> simp [initial,remnant,front,Moving.W,hc,Window.charge]

end MWZ.Fields
