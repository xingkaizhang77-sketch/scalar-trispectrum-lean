module
public import MWZ.FluxLayout
/-! Which boundary data survive in a factorized SK contraction. -/
open Complex Clock Clock.Bulk Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
variable {m : ℝ} (u : Bool)
def one (m : ℝ) (u : Bool) (X Y : Block) :=
  tensor (column 1 m u X) (column 1 m (!u) Y) false
lemma weights (X Y : Block) (z : X false (index m u) = -X true (index m u)) :
    one m u X Y = deltaWeight m 1 u u * X true (index m u) * sumAt (index m (!u)) Y := by
  simp only [one,tensor,column,Fintype.sum_bool,amp,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
    Fintype.sum_unique,Bool.not_true,Bool.not_false,Bool.not_not,ite_true,Bool.false_eq_true,
    ite_false,sumAt,z]
  ring

lemma jump (hm : 0 < m) :
    deltaWeight m 1 u u = -1 / (2*(index m u:ℂ)) := by
  have z := weights_eq m 1
  cases u
  · rw [physical_jump hm,index]
    simp
  · rw [z.1,← z.2.1,physical_jump hm,index]
    simp [div_eq_mul_inv]

lemma switch (m : ℝ) (X Y : Block) :
    tensor (column 1 m u Y) (column 1 m (!u) X) true = one m (!u) X Y := by
  rw [one,Bool.not_not,← swap _ _ false]
  rfl

variable (p : Model) {j : Vec} (hj : 0 < mag j) (q : Bool)
lemma neg (v : ℝ) :
    residue p (mag j) q false v = -residue p (mag j) q true v := by
  simp [residue,spread,Moving.phase,MWZ.sign,pinch]

lemma index_sq : (index p.m u)^2=p.m^2 := by cases u <;> simp [index]
lemma index_not : index p.m (!u) = -index p.m u := by cases u <;> simp [index]

theorem join (Y : Block) :
    one p.m u (residue p (mag j) q) Y =
      (-1 / (2*(index p.m u:ℂ))) * residue p (mag j) q true (index p.m u) *
        sumAt (-index p.m u) Y := by
  rw [weights u _ _ (neg p q _),jump u (show 0 < p.m from Action.mu_pos p.principal),index_not]

lemma join_ne (hk : 0 < mag j) (hl : 0 < p.l) (ha : p.α ≠ 0) (hz : p.c ≠ 0)
    (hc : p.c ≠ 1) (Y : Block) (hy : sumAt (-index p.m u) Y ≠ 0) :
    one p.m u (residue p (mag j) q) Y ≠ 0 := by
  have a : 0 < p.m := Action.mu_pos p.principal
  have b : (index p.m u:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by cases u <;> simp [index,a.ne'])
  rw [join]
  exact mul_ne_zero (mul_ne_zero (by simp [b]) (nonzero p q true hk hl ha hz hc (index_sq u p))) hy

lemma local_only (k : ℝ) (s : ℝ) (Y : Block) :
    joinedAt s p.m u (residue p k q) Y = 0 := by
  simp [joinedAt,sumAt,residue,spread,Moving.phase,MWZ.sign,pinch]
end MWZ.Flux
