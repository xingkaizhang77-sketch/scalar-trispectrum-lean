module
public import MWZ.OpenContact
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Value of the direct half on a fixed negative surface. The same late power occurs in both terms and cancels before the switch is removed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open Clock.Bulk.SK
variable (v : ℝ) (a : Bool) (W : Cutoffs) (hb : -1 ≤ W.b)
  (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool) (hz : k+l=0)

include hl eq hz in
theorem direct_first (hv : v≠0) :
    Join.First (Branch.three p k l q a v) (Branch.fixed p l q a v) := by
  have h := (((Join.early_contact p hl q a hv).scale (plainCoef p)).add
    ((Join.early_gradient p hl q a hv).scale (gradCoef p q))).scale (Moving.phase a)
  have n : Moving.phase a ^ 2 = -1 := by cases a <;> simp [Moving.phase,MWZ.sign]
  have f : scalar k l = -mag l^2 := by
    rw [eq_neg_of_add_eq_zero_left hz,mag_square];simp [scalar,Finset.sum_neg_distrib]
  rw [Branch.fixed,dv_eq _ _ n,Branch.via,← mul_assoc (Moving.size _ _) (InIn.factor _),
    mul_comm (Moving.size _ _) (InIn.factor _),mul_assoc (InIn.factor _)]
  apply h.change
  intro w hw
  rw [Branch.three,direct_three w p hw hl eq]
  simp only [gradient,f,Moving.grad,Dyson.leg,Bulk.external,light,ofReal_neg,ofReal_pow,
    Branch.subterm,Moving.phase]
  ring

def contactAt (b : ℝ) (k l : Vec) :=
  Branch.fixed p l q a v - Join.past (Branch.three p k l q a v) b

include hl eq hz hb in
theorem open_trio (hv : v ≠ 0) :
    Tendsto (fun e => trio v a p q k l e (-W.b)) pos0 (𝓝 (contactAt v a p q W.b k l)) := by
  obtain ⟨L,g,t⟩ := trio_eval v a p hl eq q hz
  let A := Join.past (Branch.three p k l q a v) W.b
  have n : Tendsto (fun x : ℝ => -x) pos0 future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := pos0)).mono_right (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).neg
    filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
  have d := ((direct_first v a p hl eq q hz hv).converges _ W.hb).comp n
  obtain ⟨C,h⟩ := three_gap v a W hb p hl eq q
  have r : Tendsto (fun e => L e - trio v a p q k l e (-W.b) - A) pos0 (𝓝 0) := by
    have le : Tendsto (fun e : ℝ => e^2*C) pos0 (𝓝 0) := by
      simpa using (show Continuous (fun e : ℝ => e^2*C) by fun_prop).continuousWithinAt
        (s:=Ioi 0) (x:=0) |>.tendsto
    apply squeeze_zero_norm' _ le
    filter_upwards [self_mem_nhdsWithin] with e he
    apply le_of_tendsto (((g e he).sub_const (trio v a p q k l e (-W.b))).sub d).norm
    filter_upwards [h e he,self_mem_nhdsWithin] with x hx h₀
    have hn := neg_lt_zero.mpr (mem_Ioi.mp h₀)
    simp only [Function.comp_apply,Join.closing,dite_eq_left (And.intro W.hb hn),
      Branch.three,Branch.subterm,ctAt,ct,restrictTo,neg_neg] at hx ⊢
    convert hx using 2
    abel
  have i := (t.sub_const A).sub r
  rw [sub_zero] at i
  apply i.congr'
  filter_upwards with e
  abel
end MWZ.OpenEnd
