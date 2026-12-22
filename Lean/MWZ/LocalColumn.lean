module
public import MWZ.PhaseEnd
/-! Split the exchange channel including its phase-independent part.
The soft-independent term still includes the full time ordering. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed

lemma opposite (m s : ℝ) (b u : Bool) :
    amp s m b u * amp s m (!b) (!u) = amp 1 m b u * amp 1 m (!b) (!u) := by
  have unit (s : ℝ) : conj (Modes.osc m s)*Modes.osc m s = 1 := by
    rw [Modes.osc,← exp_conj,← Complex.exp_add]
    simp [ix,mul_neg]
  have h (s : ℝ) := (mul_comm _ _).trans (unit s)
  cases b <;> cases u <;> simp only [amp,term,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_true,ite_false,map_mul,starRingEnd_self_apply]
  all_goals simp only [mul_mul_mul_comm (BD.late _) _ (conj (BD.late _)) _,
    mul_mul_mul_comm (conj (BD.late _)) _ (BD.late _) _,unit,h]

lemma invariant (m s : ℝ) (u f : Bool) (X Y : Block) :
    tensor (column s m u X) (column s m (!u) Y) f =
    tensor (column 1 m u X) (column 1 m (!u) Y) f := by
  cases f <;> simp only [tensor,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [column,← mul_add,mul_mul_mul_comm (amp _ _ _ _) _ (amp _ _ _ _) _,
      opposite m s]

def products (m : ℝ) (X Y : Block) (f : Bool) :=
  ∑ u : Bool, tensor (column 1 m u X) (column 1 m (!u) Y) f

lemma labels (s m : ℝ) (X Y : Block) (f : Bool) :
    tensor (weighted s m X) (weighted s m Y) f =
    (∑ u : Bool, joinedAt s m u X Y) + products m X Y f := by
  rw [separate_labels,products]
  simp_rw [invariant m s]
end MWZ.Local
