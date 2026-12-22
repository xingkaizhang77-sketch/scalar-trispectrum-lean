module
public import MWZ.LogPlanePair
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The finite-window contributions with one and two genuine extra vertices. Fubini is applied to the full ordered integrands, before any SK sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window MWZ.Window.Split
variable {w : Cutoffs} (g : Path w) (a b c d : Bool) (s m k r : ℝ)
    (F G J K : SourceFn)

def threeBody (t : Times 3) :=
  node g a F (t 0) * twoBody g b c r m G K (t 1) (t 2) * bond g a b s m (t 0) (t 1)
def fourBody (t : Times 4) :=
  twoBody g a c k m F J (t 0) (t 2) * twoBody g b d r m G K (t 1) (t 3) *
    bond g a b s m (t 0) (t 1)

theorem three_eval (hw : w.a ≤ w.b) :
    (∫ t, threeBody g a b c s m r F G K t ∂base (window w) 3) =
    outer a b s m F (attach b c r m G K (endpoints w g c)) (endpoints w g a) (endpoints w g b) := by
  let E : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm _ _).trans finSumFinEquiv
  have h : ContinuousOn (threeBody g a b c s m r F G K) (box w 3) :=
    ((node_reg g a F 0).mul (two_reg g b c r m G K 1 2)).mul (bond_reg g a b s m 0 1)
  have l := Order.under w E (on_box h)
    (fun z t => node g a F (t 0) * twoBody g b c r m G K (t 1) (z 0) * bond g a b s m (t 0) (t 1))
    (fun _ => rfl)
  rw [l.1, ← two_eval g a b s m F _ hw]
  apply integral_congr_ae
  filter_upwards [box_mem (n := 2) w] with t ht
  rw [integral_mul_const,integral_const_mul,one w (twoBody g b c r m G K (t 1)),
    attach_eval g b c r m G K (ht 1 (mem_univ _))]
  exact mul_assoc _ _ _

lemma product (w : Cutoffs) (L R : ℝ → ℂ) :
    (∫ t : Times 2, L (t 0) * R (t 1) ∂base (window w) 2) =
      (∫ x, L x ∂window w) * ∫ y, R y ∂window w := by
  have h := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => window w)
  exact (h.integral_comp' (fun t => L t.1*R t.2)).trans (integral_prod_mul L R)

theorem four_eval (hw : w.a ≤ w.b) :
    (∫ t, fourBody g a b c d s m k r F G J K t ∂base (window w) 4) =
    outer a b s m (attach a c k m F J (endpoints w g c)) (attach b d r m G K (endpoints w g d))
      (endpoints w g a) (endpoints w g b) := by
  let E : Fin 2 ⊕ Fin 2 ≃ Fin 4 := (Equiv.sumComm _ _).trans finSumFinEquiv
  have h : ContinuousOn (fourBody g a b c d s m k r F G J K) (box w 4) :=
    ((two_reg g a c k m F J 0 2).mul (two_reg g b d r m G K 1 3)).mul (bond_reg g a b s m 0 1)
  have l := Order.under w E (on_box h)
    (fun z t => twoBody g a c k m F J (t 0) (z 0) * twoBody g b d r m G K (t 1) (z 1) *
      bond g a b s m (t 0) (t 1)) (fun _ => rfl)
  rw [l.1, ← two_eval g a b s m _ _ hw]
  apply integral_congr_ae
  filter_upwards [box_mem (n := 2) w] with t ht
  rw [integral_mul_const,product w (twoBody g a c k m F J (t 0)) (twoBody g b d r m G K (t 1)),
    attach_eval g a c k m F J (ht 0 (mem_univ _)),attach_eval g b d r m G K (ht 1 (mem_univ _))]
  exact mul_assoc _ _ _
end MWZ.LogPlane
