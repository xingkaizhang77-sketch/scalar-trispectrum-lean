module
public import MWZ.MomentScale
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ : ℝ} (h : Allowed θ θ) (a : Bool)

def Z (θ : ℝ) (a : Bool) (v : Point κ L) := (curve v.w θ θ).z a v.t
lemma coord : Pace (κ:=κ) (L:=L) (fun v => eta (Z θ a v)) := by
  apply Pace.time.dom
  intro v
  rw [Z,zNorm a v.ht,norm_real,Real.norm_eq_abs,abs_of_neg v.neg]

lemma travel_eta : Pace (κ:=κ) (L:=L) (fun v => ↑(mag v.i)*eta (Z θ a v)) := by
  apply Pace.travel.dom
  intro v
  rw [Z,norm_mul,norm_real,norm_real,zNorm a v.ht,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg v.pos.le (abs_nonneg _)),abs_of_pos v.pos,abs_of_neg v.neg]

lemma grads (u : Bool) : Pace (κ:=κ) (L:=L) (fun v => gg u v.i v.j (Z θ a v)) := by
  cases u
  · simpa only [gg,Bool.false_eq_true,ite_false,mul_one] using
      ((coord (κ:=κ) (L:=L) (θ:=θ) a).pow 2).neg
  apply ((travel_eta (θ:=θ) a).pow 2).dom
  intro v
  have b := mag_cross (r:=v.i) rfl v.eq
  rw [← mag_square,ofReal_pow,norm_pow] at b
  rw [gg,ite_eq_left rfl,norm_mul,norm_neg,norm_pow,norm_pow,norm_mul,mul_pow,mul_comm (‖(↑(mag v.i):ℂ)‖^2)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

lemma inverse_mag : Pace (κ:=κ) (L:=L) (fun v => (↑(mag v.i):ℂ)⁻¹) := by
  apply Pace.flat (abs_nonneg κ⁻¹)
  intro v
  rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos v.pos,abs_inv,abs_of_pos v.hk]
  simpa only [one_div] using one_div_le_one_div_of_le v.hk v.lo

def bulb (a y : Bool) (k : ℝ) (z : ℂ) :=
  (if y then (k:ℂ)^2 * eta z else 1+I*k*(Dyson.branchSign a*eta z)) * extNorm k

lemma bulbs (y : Bool) :
    Pace (κ:=κ) (L:=L) (fun v => bulb a y (mag v.i) (Z θ a v)) := by
  have inv := inverse_mag (κ:=κ) (L:=L)
  have n : Pace (κ:=κ) (L:=L) (fun v => extNorm (mag v.i)) := by
    simpa only [extNorm,one_div,mul_inv,inv_pow] using (Pace.const (2:ℂ)⁻¹).mul (inv.pow 3)
  cases y
  · apply Pace.mul _ n
    apply (Pace.const 1).add
    convert (Pace.const (I * Dyson.branchSign a)).mul (travel_eta (θ:=θ) a) using 1
    funext v
    ring
  convert ((Pace.const (2:ℂ)⁻¹).mul inv).mul (coord (θ:=θ) a) using 1
  funext v
  simp only [bulb,extNorm,ite_true]
  field_simp [ofReal_ne_zero.mpr v.pos.ne']
include h
lemma oscillation (p : Model) (q a : Bool) (A : ℂ) : Pace (κ:=κ) (L:=L) (fun v => phaseAt p q A (Z θ a v)) := by
  apply Pace.flat (C:=‖MWZ.Window.charge q A‖*Real.exp |p.l|) (by positivity)
  rintro ⟨w,t,i,jj,ht,_⟩
  dsimp only [Z]
  rw [phaseAt,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have y := range w h ht
  have j : |((curve w θ θ).z a t).im|≤1 := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point,abs_of_nonneg y.1] using y.2.1.trans h.small
  have g : |p.l*((curve w θ θ).z a t).im| ≤ |p.l| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) j
  cases q <;> simp <;> linarith [abs_le.mp g]


include h in
lemma interact (p : Model) (q : Bool) (x : Option Bool) :
    Pace (κ:=κ) (L:=L) (fun v => interaction p (Z θ a v) (.charged q x v.i v.j)) := by
  cases x
  · exact oscillation h _ _ _ _
  exact (oscillation h _ _ _ _).mul (grads _ _)

end MWZ.Moment

