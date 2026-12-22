module
public import MWZ.RayLift
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The angular evolution with real BD data is the continuation of the integral on the outgoing side. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane Clock.BD.Schlafli

variable {k m x y : ℝ}
lemma potential_id (k m : ℝ) (z : ℂ) :
    LogPlane.V k m z = 9/4 + (m:ℂ)^2 - 4*(argZ k z)^2 := by
  unfold LogPlane.V argZ beta eta Δ ix
  ring_nf
  simp only [I_sq]
  ring

lemma run (hk : 0<k) (hm : m ≠ 0) (x : ℝ) (hy : 0<y) (hp : y<Real.pi) :
    HasDerivAt (fun s => data k m (point x s))
      (I • act (LogPlane.V k m (point x y)) (data k m (point x y))) y := by
  let z := point x y
  have a : HasDerivAt (point x) I y := by simpa only [one_mul] using! ((dreal y).mul_const I).const_add (x:ℂ)
  have b : HasDerivAt (fun t => argZ k (point x t)) (argZ k z * I) y := by
    apply (a.cexp.const_mul (beta * k)).congr_deriv
    unfold argZ z;ring
  have c : HasDerivAt (fun t => powerZ (point x t)) (3/2 * I * powerZ z) y := by
    apply ((a.const_mul (3/2:ℂ)).cexp.mul_const BD.Schlafli.factor).congr_deriv
    unfold powerZ z;ring
  have p := positive hk hy hp x
  obtain ⟨f,g⟩ := inside m hm p
  have e := f.comp y b
  have h := g.comp y b
  have n : argZ k z ≠ 0 := ne_of_apply_ne re (by simpa only [zero_re] using p.ne')
  apply ((c.mul e).prodMk (c.mul ((e.const_mul (3/2:ℂ)).add (b.mul h)))).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,data,act,Prod.smul_mk,smul_eq_mul,acceleration,potential_id,← show z = point x y from rfl]
  congr 1
  · ring
  · field_simp
    ring

def push (k m x : ℝ) (f : ℝ → State) (y : ℝ) :=
  I • act (LogPlane.V k m (point x y)) (f y)

lemma run_edge (hk : 0<k) (hm : m ≠ 0) (x : ℝ) :
    HasDerivWithinAt (fun s => data k m (point x s))
      (push k m x (fun y => data k m (point x y)) 0) (Ici 0) 0 := by
  let u := fun s => data k m (point x s)
  have A : ContinuousOn u (Ico 0 Real.pi) := half hk x
  have h := A 0 (left_mem_Ico.mpr Real.pi_pos)
  have j : Ioo (0:ℝ) Real.pi ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT Real.pi_pos
  have t : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    (h.mono Ioo_subset_Ico_self).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr j))
  have g : Tendsto (push k m x u) (𝓝[>] 0) (𝓝 (push k m x u 0)) := by
    have b : Continuous (fun y => LogPlane.V k m (point x y)) :=
      (entire_V k m).continuous.comp (show Continuous (point x) by unfold point;fun_prop)
    rw [nhds_prod_eq] at t
    have p := ((b.tendsto 0).mono_left nhdsWithin_le_nhds).mul t.fst
    exact (t.snd.prodMk_nhds ((t.snd.const_mul 3).sub p)).const_smul I
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) Real.pi) _ (h.mono Ioo_subset_Ico_self) j
  · apply g.congr'
    filter_upwards [j] with y hy
    exact (run hk hm x hy.1 hy.2).deriv.symm
  · intro y hy
    exact (run hk hm x hy.1 hy.2).differentiableAt.differentiableWithinAt
end MWZ.Ray
