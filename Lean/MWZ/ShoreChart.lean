module
public import MWZ.ShoreSingle
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Pass to one-dimensional time only after combining the branch weights. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

variable {β : ℝ} {f g : Wave} (A : Early β f)
include A in
lemma endpoint_meas (L : Later β g) (b : ℝ) :
    StronglyMeasurable (OpenEnd.endpoint A g true b) := by
  let S := {z : ℝ × ℝ | z.2 ∈ strip b z.1 true}
  have s : MeasurableSet S := by
    simp [S,strip,Rate.low]
    measurability
  have m : StronglyMeasurable A.tailLimit :=
    stronglyMeasurable_of_tendsto pos0 (f:=Early.tailValue f) (tail_meas A)
      (tendsto_pi_nhds.mpr A.converges)
  let r := m.aestronglyMeasurable.mul (L.cont.aestronglyMeasurable (μ:=volume) measurableSet_Ioi)
  have j := ((r.stronglyMeasurable_mk.comp_measurable
    (measurable_snd : Measurable (@Prod.snd ℝ ℝ))).indicator s).integral_prod_right'
      (ν := volume.restrict (Ioi (0:ℝ)))
  convert j using 1
  funext c
  apply integral_congr_ae
  filter_upwards [r.ae_eq_mk] with z hz
  simp only [indicator,S,mem_ofPred_eq,Function.comp_apply,Pi.mul_apply] at hz ⊢
  rw [hz]

variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

include hl eq in
theorem wing_meas (b : ℝ) : StronglyMeasurable (wingSum p hl eq q b) := by
  have m {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y a : Bool) (v : ℝ) :
      StronglyMeasurable (shells p hl eq q y a v b) := by
    have h (d : Bool) := endpoint_meas (earlier_bound p q y v hl eq false d).some
      (Branch.later_bound p hl eq q y a v false d) b
    exact (h true).add (h false)
  have j (i : Bool) : StronglyMeasurable (Order.basis p i) := by
    unfold Order.basis Bulk.power
    apply Measurable.stronglyMeasurable
    fun_prop
  unfold wingSum oneWing
  apply StronglyMeasurable.add <;> apply Finset.stronglyMeasurable_fun_sum <;>
    intro i _ <;> apply Finset.stronglyMeasurable_fun_sum <;> intro u _ <;>
    exact (j u).mul ((m _ _ _ _ _).add (m _ _ _ _ _))

def extra (s t : Vec) (δ : ℝ) (x : ℝ × ℝ) (u : ℝ) :=
  Strip.weightTime u * arc p q s t δ (wingSum p hl eq q) x ![u]

include hl eq in
lemma chart (s t : Vec) (δ : ℝ) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) (d : -1 ≤ x.2) (h : x.1≤1) :
    (∫ z, arc p q s t δ (fun b c => line p hl eq q true b c - line p hl eq q false b c) x z ∂short x) =
      ∫ u in (-1:ℝ)..x.2, Strip.integr p (eq.symm ▸ hl) hl q (by norm_num : (-1:ℝ)<0)
        ![true] s t δ x u + extra p q hl eq s t δ x u := by
  let J := arc p q s t δ (fun b c => line p hl eq q true b c - line p hl eq q false b c) x
  have y (z : Times 1) : (![z 0] : Times 1) = z := by funext i;fin_cases i;rfl
  have w := Split.one (Wedge.W (-1) x.2) (fun t => J ![t])
  rw [Wedge.window_eq (by norm_num) hx.2] at w
  conv_rhs at w => rw [window,Dyson.Chart.integral _ d]
  simp only [y] at w
  change (∫ z, J z ∂short x) = _
  rw [short,Wedge.window_eq (by norm_num) hx.2,w]
  apply intervalIntegral.integral_congr
  intro u hu
  change u ∈ uIcc (-1) x.2 at hu
  rw [uIcc_of_le d] at hu
  have a : -1≤x.1*u := by nlinarith [mul_le_mul_of_nonneg_left hu.1 hx.1.le]
  have v := jump p hl eq q (mul_neg_of_pos_of_neg hx.1 hx.2) a (mul_le_mul_of_nonneg_left hu.2 hx.1.le)
  change Strip.weightTime u * J ![u] = _
  simp only [J,arc,Matrix.cons_val_zero,v,Strip.integr,Strip.kernel,Strip.late,extra]
  ring
end MWZ.Shore
