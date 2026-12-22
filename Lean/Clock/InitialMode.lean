module
public import Clock.InitialLimit
/-! Diagonalize the constant-frequency part of the incoming mode equation.
After removing each plane wave, the residual derivative is O(T⁻²). -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def H (u : Wave) (T : ℝ) := u (-T)/↑(-T:ℝ)
def J (u du : Wave) (T : ℝ) := du (-T)/↑(-T:ℝ) - u (-T)/(T:ℂ)^2
def D (r s : ℝ) (u du : Wave) (T : ℝ) := (H u T + (s:ℂ)*J u du T/(I*r))/2
def demod (r s : ℝ) (u du : Wave) (T : ℝ) := exp (I*r*s*T)*D r s u du T
def extra (m : ℝ) := Δ m*(3-Δ m)-2

variable {r s m : ℝ} {u du : Wave} {T : ℝ}

theorem H_deriv (hu : Free r (Δ m) u du) (hT : 0 < T) :
    HasDerivAt (H u) (-J u du T) T := by
  have d := (hu.d (-T) (neg_lt_zero.mpr hT)).scomp T (hasDerivAt_id' T).neg
  have hn := ofReal_ne_zero.mpr hT.ne'
  apply (d.div ((dreal T).neg) (neg_ne_zero.mpr hn)).congr_of_eventuallyEq
    (.of_forall fun _ => by simp [H]) |>.congr_deriv
  simp only [J,ofReal_neg,Function.comp_apply,neg_smul,Pi.neg_apply,one_smul]
  field_simp
  ring

theorem J_deriv (hu : Free r (Δ m) u du) (hT : 0 < T) :
    HasDerivAt (J u du) (((r:ℂ)^2 + extra m/(T:ℂ)^2)*H u T) T := by
  have d := (hu.d (-T) (neg_lt_zero.mpr hT)).scomp T (hasDerivAt_id' T).neg
  have v := (hu.dd (-T) (neg_lt_zero.mpr hT)).scomp T (hasDerivAt_id' T).neg
  have hn := ofReal_ne_zero.mpr hT.ne'
  apply ((v.div ((dreal T).neg) (neg_ne_zero.mpr hn)).sub
    (d.div ((dreal T).pow 2) (pow_ne_zero _ hn))).congr_of_eventuallyEq
      (.of_forall fun _ => by simp [J]) |>.congr_deriv
  simp only [H,ofReal_neg,Function.comp_apply,neg_smul,Pi.neg_apply,one_smul,potential,extra,Pi.pow_apply]
  field_simp
  ring

theorem demod_deriv (hu : Free r (Δ m) u du) (hr : 0<r) (hs : s^2=1) (hT : 0 < T) :
    HasDerivAt (demod r s u du)
      (exp (I*r*s*T) * ((s:ℂ)*extra m/(2*I*r)) * H u T / (T:ℂ)^2) T := by
  have d := ((H_deriv hu hT).add (((J_deriv hu hT).const_mul (s:ℂ)).div_const
    (I*r))).div_const 2
  apply ((((dreal T).const_mul (I*r*s)).cexp).mul d).congr_deriv
  have rn := ofReal_ne_zero.mpr hr.ne'
  have tn := ofReal_ne_zero.mpr hT.ne'
  have se : (s:ℂ)^2=1 := by exact_mod_cast hs
  simp only [Pi.add_apply]
  field_simp
  ring_nf
  simp only [I_sq,se]
  ring

theorem H_bound (bd : BDData r s u du) : H u =O[atTop] fun _ => (1:ℝ) :=
  bd.incoming.1.comp_tendsto tendsto_neg_atTop_atBot

theorem J_bound (bd : BDData r s u du) : J u du =O[atTop] fun _ => (1:ℝ) := by
  have h := (bd.incoming.2.isBigO_one ℝ).add (bd.incoming.1.const_mul_left (freq r s))
  have a := h.comp_tendsto tendsto_neg_atTop_atBot
  have b := (H_bound bd).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.isBigO_one ℝ)
  simp only [one_mul] at b
  apply (a.add b).congr_left
  intro T
  simp only [Function.comp_apply,H,J,ofReal_neg,ofReal_inv]
  ring

theorem demod_bound {d : ℝ} (bd : BDData r s u du) :
    demod r d u du =O[atTop] fun _ => (1:ℝ) := by
  have e : (fun T : ℝ => exp (I*r*d*T)) =O[atTop] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun _ => by simp [norm_exp]
  have h := (H_bound bd).add ((J_bound bd).const_mul_left ((d:ℂ)/(I*r)))
  have a := e.mul (h.const_mul_left ((2:ℂ)⁻¹))
  simp only [one_mul] at a
  apply a.congr_left
  intro T
  unfold demod D
  ring

end Clock.Bulk.SK.Initial
