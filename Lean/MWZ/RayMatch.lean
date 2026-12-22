module
public import Mathlib.Analysis.Calculus.Deriv.Star
public import MWZ.RayEquation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Identify the physical logarithmic modes on the two outgoing sectors. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane Clock.BD.Schlafli

variable {k m y : ℝ}
theorem agree (hk : 0<k) (hm : m≠0) (x : ℝ) (hy : 0≤y) (hp : y<Real.pi) :
    pos k m (point x y) = powerZ (point x y)*continuation m (argZ k (point x y)) := by
  let A := fun s => continueMode k m (BD.Schlafli.mode k m) (dmode k m) (point x s)
  let B := fun s => data k m (point x s)
  let Z := fun s => A s - B s
  have d (s : ℝ) : HasDerivAt A (push k m x A s) s := by
    have j : HasDerivAt (point x) I s := by simpa only [one_mul] using! ((dreal s).mul_const I).const_add (x:ℂ)
    exact (eqn (BD.Schlafli.free hk hm) (point x s)).scomp s j
  have g : Icc 0 y ⊆ Ico (0:ℝ) Real.pi := fun _ h => ⟨h.1,h.2.trans_lt hp⟩
  have c : ContinuousOn Z (Icc 0 y) :=
    ContinuousOn.sub (fun s _ => (d s).continuousAt.continuousWithinAt) ((half hk x).mono g)
  have l (t) (h : t ∈ Ico 0 y) : HasDerivWithinAt Z (push k m x Z t) (Ici t) t := by
    have e : HasDerivWithinAt B (push k m x B t) (Ici t) t := by
      rcases h.1.eq_or_lt with a|a
      · subst t; exact run_edge hk hm x
      · exact (run hk hm x a (h.2.trans hp)).hasDerivWithinAt
    apply (((d t).hasDerivWithinAt).sub e).congr_deriv
    simp only [push,Z,← smul_sub,act_sub]
  have z : Z 0 = 0 := by
    simp only [Z,B,base]
    simp only [A,point,ofReal_zero,zero_mul,add_zero,continue_real (BD.Schlafli.free hk hm),sub_self]
  obtain ⟨C,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=y)).exists_bound_of_continuousOn
    (((entire_V k m).continuous.comp (show Continuous (point x) by unfold point;fun_prop)).continuousOn)
  have u (t) (h : t ∈ Ico 0 y) : ‖push k m x Z t‖ ≤ (3+C)*‖Z t‖ := by
    rw [push,norm_smul,norm_I,one_mul]
    exact (act_le _ _).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (b t (Ico_subset_Icc_self h))) (norm_nonneg _))
  have j := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right c l z u y (right_mem_Icc.mpr hy)
  exact congrArg Prod.fst (sub_eq_zero.mp j : A y = B y)

theorem reflect (hk : 0<k) (hm : m≠0) (z : ℂ) :
    neg k m z = conj (pos k m (conj z)) := by
  have a := Complex.analyticOnNhd_univ_iff_differentiable.mpr (neg_diff k m)
  have d : Differentiable ℂ (conj ∘ pos k m ∘ conj) := fun x => by simpa using (pos_diff k m (conj x)).conj_conj
  have b := Complex.analyticOnNhd_univ_iff_differentiable.mpr d
  have l : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.mp ht).ne'
  have h := a.eq_of_frequently_eq b (l.frequently (Eventually.of_forall (fun t => by
    simp [Function.comp,neg_real hk hm,pos_real hk hm])).frequently)
  exact congrFun h z
end MWZ.Ray
