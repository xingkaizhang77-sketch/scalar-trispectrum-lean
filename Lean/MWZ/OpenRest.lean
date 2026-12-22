module
public import MWZ.OpenRegion
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! On the rest of the domain the opposite time bounds the maximum, up to the finite reference interval. The diagonal is null for the conformal measure. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {ι : Type} {l₀ : Filter ι} {E B : ι → ℝ} {b : ℝ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable (H : Path l₀ E B b) (o : Bool)

def corner (k l : Vec) (e b c : ℝ) :=
  ((Rate.free o)ᶜ).indicator ((gate b c o).indicator (arm p q y a₀ v k l e))

include hl eq H in
lemma corner_major : UniformMajor Rate.space l₀ o (fun x => corner p q y a₀ v o k l (E x) (B x)) := by
  intro d hd
  have h : Integrable (arm p q y a₀ v k l d) Rate.space := Rate.pure p hl eq q y a₀ v hd
  refine ⟨_,h.norm.const_mul (Real.exp d),?_⟩
  filter_upwards [H.shrinks.eventually self_mem_nhdsWithin] with x he
  intro c
  filter_upwards [Tilt.support 2,off] with t ht hne
  simp only [corner]
  by_cases j : t ∈ (Rate.free o)ᶜ
  · rw [indicator_of_mem j]
    by_cases r : t ∈ gate (B x) c o
    · rw [indicator_of_mem r,arm,arm,norm_mul,norm_mul,← mul_assoc,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [simple_norm,simple_norm,Rate.weight,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (size ht j r hne) hd.le,
        mul_nonneg (mem_Ioi.mp he).le (norm_nonneg t)]
    rw [indicator_of_notMem r,norm_zero,mul_zero]
    positivity
  rw [indicator_of_notMem j,norm_zero,mul_zero]
  positivity

include hl eq H in
theorem rest_limit [l₀.IsCountablyGenerated] :
    Tame l₀ o (fun x c => ∫ t, corner p q y a₀ v o k l (E x) (B x) c t ∂Rate.space)
      (fun c => ∫ t, corner p q y a₀ v o k l 0 b c t ∂Rate.space) := by
  refine integrate (corner_major p hl eq q y a₀ v H o) ?_ ?_
  · filter_upwards [H.shrinks.eventually self_mem_nhdsWithin] with x he
    intro c
    exact (((Rate.pure p hl eq q y a₀ v (mem_Ioi.mp he)).indicator
      (gate_ms (B x) c o)).indicator (Rate.free_ms o).compl).aestronglyMeasurable
  intro c
  filter_upwards [Tilt.support 2] with t ht
  have h : Continuous (fun e => corner p q y a₀ v o k l e b c t) := by
    unfold corner indicator
    split
    · split
      · unfold arm simple;fun_prop
      exact continuous_const
    exact continuous_const
  apply ((h.tendsto 0).comp (H.shrinks.mono_right nhdsWithin_le_nhds)).congr'
  filter_upwards [H.gate_eq c o ht] with x hx
  by_cases j : t ∈ gate b c o
  · by_cases f : t ∈ (Rate.free o)ᶜ
    · simp only [Function.comp_apply,corner,indicator_of_mem f,indicator_of_mem j,indicator_of_mem (hx.mpr j)]
    simp only [Function.comp_apply,corner,indicator_of_notMem f]
  by_cases f : t ∈ (Rate.free o)ᶜ
  · simp only [Function.comp_apply,corner,indicator_of_mem f,indicator_of_notMem j,indicator_of_notMem (mt hx.mp j)]
  simp only [Function.comp_apply,corner,indicator_of_notMem f]

def piece (k l : Vec) (e b c : ℝ) :=
  ∫ t in gate b c o, arm p q y a₀ v k l e t ∂Rate.space

def wing (d : Bool) (c : ℝ) :=
  sliceEnd (b:=b) p hl eq q y a₀ v o d true c + sliceEnd (b:=b) p hl eq q y a₀ v o d false c

def edge (c : ℝ) :=
    (if o then wing (b:=b) p hl eq q y a₀ v o false c
     else wing (b:=b) p hl eq q y a₀ v o true c + wing (b:=b) p hl eq q y a₀ v o false c) +
    ∫ t, corner p q y a₀ v o k l 0 b c t ∂Rate.space

include H in
theorem piece_limit [l₀.IsCountablyGenerated] :
    Tame l₀ o (fun x => piece p q y a₀ v o k l (E x) (B x)) (edge (b:=b) p hl eq q y a₀ v o) := by
  have a := rest_limit p hl eq q y a₀ v H o
  have i := region_limit p hl eq q y a₀ v H o false (by simp)
  have h : Tame l₀ o (fun x c => ∫ t in Rate.free o, (gate (B x) c o).indicator
      (arm p q y a₀ v k l (E x)) t ∂Rate.space)
      (fun c => if o then wing (b:=b) p hl eq q y a₀ v o false c
        else wing (b:=b) p hl eq q y a₀ v o true c + wing (b:=b) p hl eq q y a₀ v o false c) := by
    cases o
    · apply ((region_limit p hl eq q y a₀ v H false true (by simp)).add i).change
      filter_upwards [H.shrinks.eventually self_mem_nhdsWithin] with x hx
      intro c
      have u : Integrable (arm p q y a₀ v k l (E x)) Rate.space := Rate.pure p hl eq q y a₀ v (mem_Ioi.mp hx)
      have g := u.indicator (gate_ms (B x) c false)
      have d : Disjoint (wedge true) (wedge false) := by
        rw [disjoint_left]
        simp only [Past.wedge,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq,max_lt_iff]
        exact fun t a j => not_lt_of_ge a.1.le j.1
      exact (setIntegral_union d (wedge_meas false) g.integrableOn g.integrableOn).symm
    exact i
  apply (h.add a).change
  filter_upwards [H.shrinks.eventually self_mem_nhdsWithin] with x hx
  intro c
  have u : Integrable (arm p q y a₀ v k l (E x)) Rate.space := Rate.pure p hl eq q y a₀ v (mem_Ioi.mp hx)
  rw [corner,integral_indicator (Rate.free_ms _).compl,
    integral_add_compl (Rate.free_ms _) (u.indicator (gate_ms _ _ _)),integral_indicator (gate_ms _ _ _)]
  rfl
end MWZ.OpenEnd
