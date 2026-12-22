module
public import MWZ.MomentFactors
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ A : ℝ} {f g : Point κ L → ℂ} {r s : ℝ}
def Fall (f : Point κ L → ℂ) (r : ℝ) : Prop :=
  ∃ B : Point κ L → ℂ, Pace B ∧ ∀ v, ‖f v‖ ≤ ‖B v‖ * Real.exp (r*v.x)

lemma Fall.mul (hf : Fall f r) (hg : Fall g s) : Fall (fun v => f v*g v) (r+s) := by
  obtain ⟨B,b,t⟩ := hf
  obtain ⟨C,c,u⟩ := hg
  refine ⟨_,b.mul c,fun v => ?_⟩
  rw [norm_mul,norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul (t v) (u v) (norm_nonneg _) (by positivity)

lemma Pace.left (hf : Pace f) (hg : Fall g s) : Fall (fun v => f v*g v) s := by
  have k : Fall f 0 := ⟨f,hf,by simp⟩
  simpa only [zero_add] using k.mul hg

lemma Fall.closed (hf : Fall f r) (hr : r<0) : ∃ C : ℝ, 0≤C ∧ ∀ v, ‖f v‖≤C := by
  obtain ⟨B,u,t⟩ := hf
  obtain ⟨C,n,x⟩ := u _ (neg_pos.mpr hr)
  refine ⟨C,n,fun v => (t v).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right (x v) (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]

variable (ht : Allowed θ θ) (a : Bool) (p : Model)
include ht
lemma bulb_exp (v : Point κ L) :
    ‖exp (-I*mag v.i*Dyson.branchSign a*eta (Z θ a v))‖ ≤ Real.exp (-(2/3)*θ*v.x) := by
  rcases v with ⟨w,t,i,j,ht',hκ,hk,_,_⟩
  have hi := hκ.trans_le hk
  dsimp only [Point.x,Z]
  obtain ⟨l,u,r,_⟩ := range w ht ht'
  have n := neg_pos.mpr (ht'.2.trans_lt w.hb)
  have j' := mul_le_mul_of_nonneg_left (trig l (u.trans ht.small)).1 n.le
  have z : 2/3*θ*(w.b-t) ≤ -t*Real.sin (tilt w θ θ t) := by linarith
  rw [norm_exp,Real.exp_le_exp,coordinates]
  cases a <;> simp [-Real.log_neg_eq_log,eta,Ray.onRay,Ray.point,Dyson.branchSign,mul_re,exp_im,Real.exp_log n] <;>
    linarith [mul_le_mul_of_nonneg_left z hi.le]

lemma bulb_fall (y : Bool) (i : Point κ L → Vec) (eq : ∀ v, mag (i v)=mag v.i) :
    Fall (fun v => LogPlane.lamp a (i v) y (Z θ a v)) (-(2/3)*θ) := by
  refine ⟨_,bulbs (θ:=θ) a y,fun v => ?_⟩
  simp only [LogPlane.lamp,eq,← mul_assoc]
  rw [norm_mul]
  simpa only [bulb,← mul_assoc] using mul_le_mul_of_nonneg_left (bulb_exp ht a v) (norm_nonneg (bulb a y (mag v.i) (Z θ a v)))

lemma weight (S : Point κ L → Source)
    (hS : Pace (fun v => interaction p (Z θ a v) (S v))) :
    Pace (fun v => (curve v.w θ θ).jac a v.t * volumeTerm p a 0 (S v) (Z θ a v)) := by
  have j : Pace (κ:=κ) (L:=L) (fun v =>
      (curve v.w θ θ).jac a v.t * ((eta (Z θ a v))^3)⁻¹) :=
    Pace.flat (by norm_num : (0:ℝ)≤3) (fun v => jac ht a v.ht)
  simpa only [volumeTerm,ofReal_zero,zero_mul,exp_zero,mul_one,mul_assoc] using
    j.mul ((Pace.const (I*MWZ.sign a)).mul hS)

lemma pair_decay (q : Bool) (x : Option Bool) : Fall (κ:=κ) (L:=L) (fun v =>
    node (curve v.w θ θ) a (LogPlane.pair p a 0 q v.i v.j x) v.t) (-(2/3)*θ + -(2/3)*θ) := by
  have g := weight (κ:=κ) (L:=L) ht a p (fun v => .charged q x v.i v.j) (interact ht a p q x)
  have e := ((Pace.const 2).left
    (bulb_fall (κ:=κ) (L:=L) ht a (timeFlag x) Point.i (fun _ => rfl))).mul
    (bulb_fall ht a (timeFlag x) Point.j Point.eq)
  simpa only [LogPlane.pair,node,Z,mul_assoc] using g.left e

lemma mid_decay : Fall (κ:=κ) (L:=L) (fun v =>
    node (curve v.w θ θ) a (LogPlane.center p a 0 v.i) v.t) (-(2/3)*θ) := by
  have g := weight (κ:=κ) (L:=L) ht a p (fun _ => .current)
    ((Pace.const _).mul (coord (θ:=θ) a).neg)
  simpa only [LogPlane.center,node,Z,mul_assoc] using
    g.left (bulb_fall ht a true Point.i (fun _ => rfl))

lemma mix_decay (q y : Bool) : Fall (κ:=κ) (L:=L) (fun v =>
    node (curve v.w θ θ) a (LogPlane.mix p a 0 q v.i y) v.t) (-(2/3)*θ) := by
  have s : Pace (κ:=κ) (L:=L) (fun v => interaction p (Z θ a v) (.mixing q y)) := by
    cases y
    · exact oscillation ht _ _ _ _
    exact (oscillation ht _ _ _ _).mul (coord _).neg
  simpa only [LogPlane.mix,node,Z,mul_assoc] using (weight ht a p (fun _ => .mixing q y) s).left
    (bulb_fall ht a y Point.i (fun _ => rfl))

end MWZ.Moment

