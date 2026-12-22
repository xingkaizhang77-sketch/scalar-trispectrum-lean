module
public import MWZ.ShoreEnd
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The final surface can move independently of the hard hierarchy, including the early mixing tail. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

variable {β : ℝ} {f g : Wave} (A : Early β f) {c : ℝ}
include A in
lemma wing_moves (L : Later β g) (hc : c<0) :
    Tendsto (fun h : ℝ × ℝ => OpenEnd.endpoint A g true (h.1*h.2) (h.1*c)) Wedge.joint (𝓝 0) := by
  let F := fun h : ℝ × ℝ => (strip (h.1*h.2) (h.1*c) true).indicator (fun t => A.tailLimit 1 * g t)
  have i := (L.small.const_mul (A.tailLimit 1))
  have k : Tendsto (fun h : ℝ × ℝ => ∫ z in Ioc (0:ℝ) 1, F h z) Wedge.joint (𝓝 (∫ _ in Ioc (0:ℝ) 1, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ => (i.indicator (strip_ms _ _ _)).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) i.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [((Mean.towards hc).comp Wedge.ht).eventually (Ioo_mem_nhdsLT (neg_lt_zero.mpr hz.1))] with h hh
    simp only [Function.comp_apply] at hh
    have j : z ∉ strip (h.1*h.2) (h.1*c) true := by simp [strip,Rate.low,not_lt.mpr hh.1.le]
    exact (indicator_of_notMem j _).symm
  rw [integral_zero] at k
  apply k.congr'
  filter_upwards [((Mean.towards hc).comp Wedge.ht).eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with h hh
  exact (wing_none A g hh.1.le).symm

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable {b c : ℝ}

include hl eq in
lemma corner_moves (hc : c<0) :
    Tendsto (fun h : ℝ × ℝ => ∫ t, corner p q y a₀ v true k l 0 (h.1*h.2) (h.1*c) t ∂Rate.space)
      Wedge.joint (𝓝 0) := by
  let V := arm p q y a₀ v k l 1
  have i : Integrable V Rate.space := Rate.pure p hl eq q y a₀ v one_pos
  have z (t : Times 2) : arm p q y a₀ v k l 0 t = Complex.exp ↑‖t‖ * V t := by
    simp [V,OpenEnd.arm,Past.simple,← mul_assoc,← Complex.exp_add]
  rw [show (0:ℂ) = ∫ _t, (0:ℂ) ∂Rate.space by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (i.norm.const_mul (Real.exp 2)) ?_
  · filter_upwards with h
    simp_rw [corner,show arm p q y a₀ v k l 0 = _ from funext z]
    exact (((show Continuous (fun t : Times 2 => Complex.exp ↑‖t‖) by fun_prop).aestronglyMeasurable.mul
      i.aestronglyMeasurable).indicator (gate_ms _ _ _)).indicator (Rate.free_ms _).compl
  · filter_upwards [((Mean.towards hc).comp Wedge.ht).eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with h hh
    simp only [Function.comp_apply] at hh
    filter_upwards [Tilt.support 2,OpenEnd.off] with t ht he
    by_cases a : t ∈ (Rate.free true)ᶜ
    · rw [corner,indicator_of_mem a]
      by_cases d : t ∈ gate (h.1*h.2) (h.1*c) true
      · rw [indicator_of_mem d,z,norm_mul,Complex.norm_exp,ofReal_re]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have m := OpenEnd.size ht a d he
        simp only [ite_true,abs_of_neg hh.2] at m
        exact Real.exp_le_exp.mpr (by linarith [hh.1])
      rw [indicator_of_notMem d,norm_zero]
      positivity
    rw [corner,indicator_of_notMem a,norm_zero]
    positivity
  filter_upwards [Tilt.support 2] with t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [((Mean.towards hc).comp Wedge.ht).eventually (Ioo_mem_nhdsLT (ht 0))] with h hh
  simp only [Function.comp_apply] at hh
  have j : t ∉ gate (h.1*h.2) (h.1*c) true := by simp [OpenEnd.gate,Rate.domain,not_lt.mpr hh.1.le]
  simp [corner,indicator,j]


include hl eq in
theorem edge_moves (hc : c<0) :
    Tendsto (fun h : ℝ × ℝ => edge (b:=h.1*h.2) p hl eq q y a₀ v true (h.1*c)) Wedge.joint (𝓝 0) := by
  have a (i : Bool) := wing_moves (earlier_bound p q y v hl eq false i).some
    (Branch.later_bound p hl eq q y a₀ v false i) hc
  simpa only [OpenEnd.edge,ite_true,wing,sliceEnd,zero_add] using
    ((a true).add (a false)).add (corner_moves p hl eq q y a₀ v hc)


include hl eq in
lemma mixed : Ready (fun b => OpenEnd.edge (b:=b) p hl eq q y a₀ v true) :=
  ⟨edge_small p hl eq q y a₀ v,
   fun c _ => ⟨_,fixed_end p hl eq q y a₀ v c⟩,
   fun _ hc => edge_moves p hl eq q y a₀ v hc⟩
end MWZ.Shore
