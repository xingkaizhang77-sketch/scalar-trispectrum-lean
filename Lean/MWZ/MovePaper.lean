module
public import MWZ.MovePhase
import all MWZ.FiniteCollapsed
/-! The last term of the synchronized finite formula. This definition
is used only in conclusions, never in the integrals. -/
open Complex Filter Clock
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

def a24 (α Λ c l m k u ks : ℝ) : ℝ :=
  let K := k+k
  let L := u+u
  let prodK := k*k*u*u
  let X := ks^2/(K*L)
  let N := (α^2*(K*L)^(3/2:ℝ))/(32*m*Λ^4*prodK^3*(1-Real.exp (-(2*Real.pi*m))))
  4*N*Complex.re ((Real.exp (Real.pi*(l-m))+Real.exp (-(Real.pi*(l+m)))+
    I*(1-Real.exp (-(2*Real.pi*m)))) * TeX.finiteVertex c l (Δ m) *
    conj (TeX.finiteVertex c l (Δ (-m))) * Clock.cross l m * ((X:ℂ)^ix m)) *
    Real.cos (l*Real.log (L/K))

lemma shift_X {K L m s : ℝ} (hK : 0<K) (hL : 0<L) (hm : 0<m) (hs : 0<s) :
    (↑(shift m s ^ 2 / (K*L)):ℂ)^ix m = -(↑(s^2 / (K*L)):ℂ)^ix m := by
  have e : shift m s ^ 2/(K*L) = s^2/(K*L) * Real.exp (Real.pi/m) := by
    have g : Real.exp (Real.pi/m) = Real.exp (Real.pi/(2*m))^2 := by
      rw [sq,← Real.exp_add];congr 1;ring
    rw [g,shift];ring
  have h : 0 < s^2/(K*L) := by positivity
  rw [e,← phase_power m (mul_pos h (Real.exp_pos _)),← phase_power m h,osc_mul m h (Real.exp_pos _)]
  have u : Modes.osc m (Real.exp (Real.pi/m)) = -1 := by
    rw [Modes.osc,Real.log_exp,show m*(Real.pi/m)=Real.pi by field_simp,ix,exp_pi_mul_I]
  rw [u,mul_neg_one]

lemma extract {α Λ c l m k u s : ℝ} (hk : 0<k) (hu : 0<u) (hm : 0<m) (hs : 0<s) :
    TeX.collapsedFinite α Λ c l m k k u u s -
      TeX.collapsedFinite α Λ c l m k k u u (shift m s) = 2 * a24 α Λ c l m k u s := by
  simp only [TeX.collapsedFinite,a24,shift_X (add_pos hk hk) (add_pos hu hu) hm hs,
    mul_neg,neg_re,neg_mul]
  ring

variable (p : Model) (j l : Vec)
def signalPair (ks : ℝ) (u : Bool) :=
  ∑ q : Bool, joinedAt ks p.m u (out p j q) (out p l (!q))

theorem both (hj : 0 < mag j) (hl : 0 < mag l) (ha : p.α ≠ 0)
    {s : ℝ} (hs : 0<s) :
    (∑ u : Bool, signalPair p j l s u) =
      (a24 p.α p.Λ p.c p.l p.m (mag j) (mag l) s : ℂ) := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have h := contrast p j l hj hl ha hs (shift_pos p.m hs)
  unfold paper foldedValue at h
  rw [← ofReal_sub,extract hj hl hm hs,ofReal_mul,ofReal_ofNat,← Finset.sum_sub_distrib] at h
  simp only [answer,difference hm hs,← Finset.mul_sum] at h
  unfold signalPair
  rw [Finset.sum_comm]
  exact mul_left_cancel₀ two_ne_zero h.symm
end MWZ.Moving
