module
public import MWZ.ExchangeGrade
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Decay of the external BD modes. The phase of the chemical potential is bounded on the full angular sector. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGrade
open MWZ.Pure (Allowed curve range coordinates zNorm trig jac tilt)
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {θ φ : ℝ} (h : Allowed θ φ)
lemma etaGrade (a : Bool) : Grade (Pure.entry θ φ a eta) 0 := by
  apply clockSize.dominated
  intro w _ t ht
  rw [Pure.entry,zNorm a ht,norm_real,Real.norm_eq_abs,abs_of_neg (ht.2.trans_lt w.hb)]

lemma Grade.zeroMul {f g : Entry} (hf : Grade f 0) (hg : Grade g 0) :
    Grade (fun w t => f w t*g w t) 0 := by simpa only [zero_add] using hf.mul hg

include h
lemma phase (p : Model) (q a : Bool) (A : ℂ) : Grade (Pure.entry θ φ a (phaseAt p q A)) 0 := by
  apply Grade.flat (C:=‖MWZ.Window.charge q A‖*Real.exp |p.l|) (by positivity)
  intro w _ t ht
  rw [Pure.entry,phaseAt,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have y := range w h ht
  have j : |((curve w θ φ).z a t).im|≤1 := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point,abs_of_nonneg y.1] using y.2.1.trans h.small
  have g : |p.l*((curve w θ φ).z a t).im| ≤ |p.l| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) j
  cases q <;> simp <;> linarith [abs_le.mp g]

lemma coupling (p : Model) (a : Bool) (S : Source) :
    Grade (Pure.entry θ φ a (fun z => interaction p z S)) 0 := by
  have f (u : Bool) (i j : Vec) : Grade (Pure.entry θ φ a (gg u i j)) 0 := by
    exact Grade.zeroMul (etaGrade a).sq.neg (Grade.fixed _)
  cases S with
  | charged q x i j =>
    cases x
    · exact phase h _ _ _ _
    · exact (phase h _ _ _ _).zeroMul (f _ _ _)
  | mixing q x =>
    cases x
    · exact phase h _ _ _ _
    · exact (phase h _ _ _ _).zeroMul (etaGrade _).neg
  | current => exact (Grade.fixed _).zeroMul (etaGrade _).neg
  | contact => exact phase h _ _ _ _
  | neutral => exact (Grade.fixed _).zeroMul (f _ _ _)


lemma external (a : Bool) (i : Vec) (hi : 0<mag i) :
    Grade (Pure.entry θ φ a (fun z => exp (-I*mag i*Dyson.branchSign a*eta z))) (Pure.energy θ (mag i)) := by
  apply Grade.simple zero_le_one
  intro w hw t ht
  obtain ⟨l,u,r,_⟩ := range w h ht
  have n := neg_pos.mpr (ht.2.trans_lt w.hb)
  have j := mul_le_mul_of_nonneg_left (trig l (u.trans h.small)).1 n.le
  have z : 2/3*θ*(w.b-t) ≤ -t*Real.sin (tilt w θ φ t) := by linarith
  rw [Pure.entry,norm_exp,one_mul,Real.exp_le_exp,coordinates]
  cases a <;> simp [-Real.log_neg_eq_log,eta,Ray.onRay,Ray.point,Dyson.branchSign,mul_re,exp_im,Real.exp_log n,Pure.energy] <;>
    linarith [mul_le_mul_of_nonneg_left z hi.le]

variable (a : Bool) {e : ℝ}
lemma damp (he : 0≤e) :
    Grade (Pure.entry θ φ a (fun z => exp (e*eta z))) 0 := by
  apply Grade.flat zero_le_one
  intro u _ t ht
  obtain ⟨l,y,_,_⟩ := range u h ht
  rw [Pure.entry,norm_exp,Real.exp_le_one_iff,sw_re]
  have c : 0 ≤ Real.cos ((curve u θ φ).z a t).im := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point] using (trig l (y.trans h.small)).2
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (Real.exp_pos _).le) c

lemma source (p : Model) (S : Source) (he : 0≤e) :
    Grade (fun u t => (curve u θ φ).jac a t * volumeTerm p a e S ((curve u θ φ).z a t)) 0 := by
  have j : Grade (fun u t => (curve u θ φ).jac a t * ((eta ((curve u θ φ).z a t))^3)⁻¹) 0 :=
    Grade.flat (by norm_num : (0:ℝ)≤3) (fun _ _ _ ht => jac h a ht)
  have f := j.zeroMul ((damp h a he).zeroMul
    ((Grade.fixed (I*MWZ.sign a)).zeroMul (coupling h p a S)))
  simpa only [Pure.entry,volumeTerm,mul_assoc] using f

omit h in
lemma Grade.prefix {f g : Entry} {d : ℝ} (hf : Grade f 0) (hg : Grade g d) :
    Grade (fun w t => f w t*g w t) d := by simpa only [zero_add] using hf.mul hg

lemma lamp (i : Vec) (l : Bool) (hi : 0<mag i) :
    Grade (Pure.entry θ φ a (LogPlane.lamp a i l)) (Pure.energy θ (mag i)) := by
  let c := fun z => if l then (mag i:ℂ)^2 * eta z else 1+I*mag i*(Dyson.branchSign a*eta z)
  have j : Grade (Pure.entry θ φ a c) 0 := by
    cases l
    · exact (Grade.fixed _).add ((Grade.fixed _).zeroMul ((Grade.fixed _).zeroMul (etaGrade a)))
    · exact (Grade.fixed _).zeroMul (etaGrade a)
  exact j.prefix ((Grade.fixed _).prefix (external h a i hi))

variable (p : Model) (q : Bool) {i j : Vec}
lemma pairG (he : 0≤e) (hi : 0<mag i) (hj : 0<mag j) (x : Option Bool) :
    Grade (Pure.vertex θ φ a (pair p a e q i j x)) (Pure.energy θ (mag i)+Pure.energy θ (mag j)) := by
  have s := (source h a p (.charged q x i j) he).prefix
    (((Grade.fixed 2).prefix (lamp h a i (timeFlag x) hi)).mul (lamp h a j (timeFlag x) hj))
  unfold Pure.vertex
  simpa only [Pure.entry,node,LogPlane.pair,mul_assoc] using s
lemma centerG (he : 0≤e) (hi : 0<mag i) :
    Grade (Pure.vertex θ φ a (center p a e i)) (Pure.energy θ (mag i)) := by
  unfold Pure.vertex
  simpa only [Pure.entry,node,LogPlane.center,mul_assoc] using
    (source h a p .current he).prefix (lamp h a i true hi)
lemma mixG (he : 0≤e) (hi : 0<mag i) (y : Bool) :
    Grade (Pure.vertex θ φ a (LogPlane.mix p a e q i y)) (Pure.energy θ (mag i)) := by
  unfold Pure.vertex
  simpa only [Pure.entry,node,LogPlane.mix,mul_assoc] using
    (source h a p (.mixing q y) he).prefix (lamp h a i y hi)

end MWZ.ExchangeGrade
