module
public import MWZ.TieTest
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Integrate the direct vertex only between the insertion time and the common late surface. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {F : Weight 1} (fg : ∀ w, Order.acceptable w F) (fu : ∀ r, Uniform (F r))
  (v : ℝ) (a : Bool) {b t : ℝ} (hb : b<0)

def interval (F : Weight 1) (b t : ℝ) :=
  ∫ x : Times 1, {x : Times 1 | t < x 0}.indicator (raw F 0 v ![a]) x
    ∂Window.base (Span.past b) 1

lemma interval_eq (F : Weight 1) (ht : t<0) (hb : b<0) :
    interval v a F b t = Split.moment (restrictTo t b ht hb) F 0 v ![a] := by
  have := Span.total hb
  have h : NullSingletonClass (Span.past b) := by unfold Span.past;infer_instance
  let W := restrictTo t b ht hb
  have k : {x : Times 1 | t < x 0} =ᵐ[Window.base (Span.past b) 1] box W 1 := by
    filter_upwards [Span.supp b hb,
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => Span.past b) 0).ae
        (Ioi_ae_eq_Ici (a:=t))] with x hx he
    change (t < x 0) ↔ (t ≤ x 0) at he
    simp only [box,Set.mem_pi,W,restrictTo,mem_univ,true_implies]
    exact ⟨fun u i => by fin_cases i; exact ⟨u.le,hx 0 (mem_univ _)⟩,
      fun u => he.mpr (u 0).1⟩
  rw [interval,integral_indicator (measurableSet_lt measurable_const (measurable_pi_apply 0)),
    Measure.restrict_congr_set k,show (Window.base (Span.past b) 1).restrict (box W 1) = _ from Span.cut W]
  rfl

include fg fu hb in
lemma interval_meas : StronglyMeasurable (interval v a F b) := by
  have := Span.total hb
  let S := {z : ℝ × Times 1 | z.1 < z.2 0}
  have s : MeasurableSet S := measurableSet_lt measurable_fst
    ((measurable_pi_apply 0).comp measurable_snd)
  have g : AEStronglyMeasurable (raw F 0 v ![a]) (Window.base (Span.past b) 1) := by
    have z := (Rate.outer_int fg fu 0 v ![a] hb one_pos).aestronglyMeasurable
    have c : Continuous (Tilt.switch (n:=1) 1) := by unfold Tilt.switch Tilt.length;fun_prop
    have d : Continuous (fun t : Times 1 => (Tilt.switch 1 t)⁻¹) := c.inv₀ (fun t => ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    apply (z.mul d.aestronglyMeasurable).congr
    refine .of_forall fun x => ?_
    change Tilt.tilt 1 F ![a] x * _ * (Tilt.switch 1 x)⁻¹ = _
    have n : Tilt.switch 1 x ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [← div_eq_mul_inv,Tilt.tilt,raw,mul_assoc,mul_div_cancel_left₀ _ n]
  have f := ((g.stronglyMeasurable_mk.comp_measurable
    (measurable_snd (α:=ℝ))).indicator s).integral_prod_right' (ν:=Window.base (Span.past b) 1)
  convert f using 1
  funext c
  apply integral_congr_ae
  filter_upwards [g.ae_eq_mk] with x hx
  simp only [indicator,S,mem_ofPred_eq,Function.comp_apply,hx]


include fg fu hb in
lemma interval_bound {d : ℝ} (hd : 0<d) :
    ∃ M : ℝ, ∀ t, Rate.weight d t true * ‖interval v a F b t‖ ≤ M := by
  let Q := fun x : Times 1 => Tilt.tilt d F ![a] x * Bulk.power (Δ v) (x 0)
  refine ⟨∫ x, ‖Q x‖ ∂Window.base (Span.past b) 1, fun t => ?_⟩
  rw [← Real.norm_of_nonneg (Rate.weights hd t true).1.le,← norm_smul,interval,← integral_smul]
  apply norm_integral_le_of_norm_le (Rate.outer_int fg fu 0 v ![a] hb hd).norm
  filter_upwards [Span.supp b hb] with x hx
  rw [norm_smul,Real.norm_of_nonneg (Rate.weights hd t true).1.le]
  by_cases g : t < x 0
  · have y := (show x 0 ≤ b from hx 0 (mem_univ _)).trans_lt hb
    rw [indicator_of_mem (show x ∈ {z : Times 1 | t < z 0} from g)]
    simp only [raw,Tilt.tilt,norm_mul,← mul_assoc]
    gcongr
    simp [Rate.weight,Tilt.switch,Tilt.length,Complex.norm_exp,
      abs_of_neg y,abs_of_neg (g.trans y)]
    exact mul_le_mul_of_nonneg_left g.le hd.le
  rw [indicator_of_notMem (show x ∉ {z : Times 1 | t < z 0} from g),norm_zero,mul_zero]
  exact norm_nonneg _



end MWZ.Tie

