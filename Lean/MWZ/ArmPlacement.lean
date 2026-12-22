module
public import MWZ.CrossEffects
/-! Identify the finite Green boundary separately for either placement of the
hard pair. The contour signs of the current vertex are included once. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

def homogeneous (k : ℝ) (q : Bool) (u : ℝ) :=
  (p.α/p.Λ:ℂ) * p.c * (k:ℂ)^(-(3/2:ℂ) + ix (Flux.chem p q+u)) *
    (if q then conj (BD.g p.l p.m (-u)) else BD.g p.l p.m u)

def surface (k : ℝ) (q : Bool) (v : ℝ) :=
  (Δ v - Δ (-v)) / (2*Δ v) * extNorm k * homogeneous p k q (-v)

def insertion (k : ℝ) (q : Bool) : Block := fun b v =>
  Moving.phase b * multiplier p * (2 * surface p k q v)

theorem wronskian (k : ℝ) (q : Bool) (v : ℝ) :
    surface p k q v = pinch (Δ v) (Flux.final p k q v) := by
  have d : Δ v - Δ (-v) = 2 * ix v := by simp [Δ,ix];ring
  rw [surface,d,homogeneous,Flux.final,Flux.signed,neg_neg,sub_eq_add_neg,pinch]
  ring

theorem full_arm (i : Vec) (q : Bool) :
    Common.arm p i q = out p i q + insertion p (mag i) q := by
  funext b v
  simp only [Common.arm,Pi.sub_apply,Pi.add_apply,Flux.residue,Flux.spread,
    insertion,wronskian,pinch]
  ring

lemma opposite (k : ℝ) (q : Bool) (v : ℝ) :
    insertion p k q false v = -insertion p k q true v := by
  simp [insertion,Moving.phase,MWZ.sign]

theorem later (j : Vec) (q : Bool) (v : ℝ) :
    sumAt v (Common.arm p j q) = sumAt v (out p j q) := by
  rw [full_arm]
  simp only [sumAt,Pi.add_apply,opposite]
  ring

theorem earlier (i : Vec) (q u : Bool) :
    Join.packet p u (Common.arm p i q) =
      Join.packet p u (out p i q) -
      insertion p (mag i) q true (index p.m u)/(2*(index p.m u:ℂ)) := by
  have e : Join.packet p u (insertion p (mag i) q) =
      deltaWeight p.m 1 u u * insertion p (mag i) q true (index p.m u) := by
    simp only [Join.packet,Fintype.sum_bool,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
      Fintype.sum_unique,amp,Bool.not_not,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,opposite]
    ring
  rw [full_arm,show Join.packet p u (out p i q + insertion p (mag i) q) =
    Join.packet p u (out p i q) + Join.packet p u (insertion p (mag i) q) by
      simp only [Join.packet,Pi.add_apply,mul_add,Finset.sum_add_distrib],
    e,Flux.jump u (show 0<p.m from Action.mu_pos p.principal)]
  ring

theorem both (K : Mom) (q u : Bool) :
    Cross.amplitudes p K q u =
      Join.packet p u (Common.arm p (K 1) q) *
        sumAt (index p.m (!u)) (Common.arm p (K 3) (!q)) ∧
    Cross.amplitudes p K q u =
      (Join.packet p u (out p (K 1) q) -
       insertion p (mag (K 1)) q true (index p.m u)/(2*(index p.m u:ℂ))) *
      sumAt (index p.m (!u)) (out p (K 3) (!q)) := by
  rw [later, Cross.amplitudes,Join.answer,earlier]
  exact ⟨rfl,rfl⟩

end MWZ.Arm
