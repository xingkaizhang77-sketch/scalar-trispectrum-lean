module
public import MWZ.RayLines
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Convergence with one common past endpoint, including zero switching. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {θ φ A : ℝ} (h : Allowed θ φ) (hA : 0≤A)
include h hA
theorem two (w : Cutoffs) (a b : Bool) {s m : ℝ} (hm : m≠0) (hs : 0<s) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G : SourceFn}
    (hF : Held w.b θ φ a F (budget w.b θ A s))
    (hG : Held w.b θ φ b G (budget w.b θ A s)) :
    Limit (n:=2) w θ φ (fun {_} g y => twoBody g a b s m F G (y 0) (y 1)) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  apply lift (C:=A*B) _ _ _ _ _ _ (by positivity)
  · intro u hu y hy
    apply (est2 h hm hA P a b hs F G (hy 0 (mem_univ _)) (hy 1 (mem_univ _))).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
  · intro u g
    exact two_reg g a b s m F G 0 1
  · intro y
    exact double w θ φ a b s m F G (y 0) (y 1)

theorem three (w : Cutoffs) (a b c : Bool) {s m r : ℝ} (hm : m≠0) (hs : 0<s) (hr : 0<r) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G J : SourceFn}
    (hF : Held w.b θ φ a F (budget w.b θ A s))
    (hG : Held w.b θ φ b G (fun z => budget w.b θ A s z * budget w.b θ A r z))
    (hJ : Held w.b θ φ c J (budget w.b θ A r)) :
    Limit (n:=3) w θ φ (fun {_} g y => threeBody g a b c s m r F G J y) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  obtain ⟨D,nD,uD⟩ := hJ
  apply lift (C:=A*B*D) _ _ _ _ _ _ (by positivity)
  · intro u hu y hy
    apply (est3 h hm hA P a b c hs hr F G J y hy).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
      | exact uD u hu _ (hy 2 (mem_univ _))
  · intro u g
    exact ((node_reg g a F 0).mul (two_reg g b c r m G J 1 2)).mul (bond_reg g a b s m 0 1)
  · intro y
    exact ((single w θ φ a F (y 0)).mul (double w θ φ b c r m G J (y 1) (y 2))).mul
      (line w θ φ a b s m (y 0) (y 1))

theorem four (w : Cutoffs) (a b c d : Bool) {s m k r : ℝ} (hm : m≠0) (hs : 0<s) (hk : 0<k) (hr : 0<r) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G J K : SourceFn}
    (hF : Held w.b θ φ a F (fun z => budget w.b θ A s z * budget w.b θ A k z))
    (hG : Held w.b θ φ b G (fun z => budget w.b θ A s z * budget w.b θ A r z))
    (hJ : Held w.b θ φ c J (budget w.b θ A k))
    (hK : Held w.b θ φ d K (budget w.b θ A r)) :
    Limit (n:=4) w θ φ (fun {_} g y => fourBody g a b c d s m k r F G J K y) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  obtain ⟨D,nD,uD⟩ := hJ
  obtain ⟨E,nE,uE⟩ := hK
  apply lift (C:=A*B*D*E) _ _ _ _ _ _ (by positivity)
  · intro u hu y hy
    apply (est4 h hm hA P a b c d hs hk hr F G J K y hy).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
      | exact uD u hu _ (hy 2 (mem_univ _))
      | exact uE u hu _ (hy 3 (mem_univ _))
  · intro u g
    exact ((two_reg g a c k m F J 0 2).mul (two_reg g b d r m G K 1 3)).mul (bond_reg g a b s m 0 1)
  · intro y
    exact ((double w θ φ a c k m F J (y 0) (y 2)).mul (double w θ φ b d r m G K (y 1) (y 3))).mul
      (line w θ φ a b s m (y 0) (y 1))

end MWZ.Pure
