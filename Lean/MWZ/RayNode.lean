module
public import MWZ.RayLight
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Bounds at actual vertices, including the Jacobian and arbitrary nonnegative switching coefficients. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {b θ φ e t : ℝ} {w : Cutoffs} (h : Allowed θ φ) (a : Bool)
include h
lemma jac (ht : t∈Icc w.a w.b) :
    ‖(curve w θ φ).jac a t * ((eta ((curve w θ φ).z a t))^3)⁻¹‖ ≤ 3 := by
  let D := derivY w θ φ t
  have x := ht.2.trans_lt w.hb
  have l : w.b/t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg_of_nonpos w.hb.le x.le,(div_le_iff_of_neg x).mpr (by simpa using ht.2)⟩
  have r : t/w.a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg_of_nonpos x.le w.ha.le,(div_le_iff_of_neg w.ha).mpr (by simpa using ht.1)⟩
  have j : t*D = θ*(w.b/t)+(φ-θ)*(t/w.a) := by
    unfold D derivY;field_simp [x.ne,w.ha.ne]
  have u : |t*D| ≤ 2 := by
    rw [j,abs_le]
    have i := mul_nonneg h.pos.le l.1
    have q := mul_le_of_le_one_right h.pos.le l.2
    have v := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.upper) r.1
    have y := mul_le_mul_of_nonpos_left r.2 (sub_nonpos.mpr h.upper)
    constructor <;> linarith [h.lower,h.small,h.pos]
  have v : ‖1+dir a (t*D)‖ ≤ 3 := by
    apply (norm_add_le _ _).trans
    have s : ‖dir a (t*D)‖ = |t*D| := by cases a <;> simp [dir,abs_mul]
    rw [norm_one,s];linarith
  have j' : (curve w θ φ).jac a t = (1+dir a (t*D))*(t:ℂ)^3 := by
    change (t:ℂ)^4*((t:ℂ)⁻¹+dir a D) = _
    rw [dir,dir,ofReal_mul];field_simp [ofReal_ne_zero.mpr x.ne]
  rw [j',norm_mul,norm_inv,norm_pow,zNorm a ht,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg x,
    mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (neg_pos.mpr x).ne'),mul_one]
  exact v
lemma damp (he : 0≤e) :
    Grade b (entry θ φ a (fun z => exp (e*eta z))) 0 := by
  apply Grade.flat zero_le_one
  intro u _ t ht
  obtain ⟨l,y,_,_⟩ := range u h ht
  rw [entry,norm_exp,Real.exp_le_one_iff,sw_re]
  have c : 0 ≤ Real.cos ((curve u θ φ).z a t).im := by
    rw [coordinates]
    cases a <;> simpa [Ray.onRay,Ray.point] using (trig l (y.trans h.small)).2
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (Real.exp_pos _).le) c

lemma source (p : Model) (S : Source) (he : 0≤e) :
    Grade b (fun u t => (curve u θ φ).jac a t * volumeTerm p a e S ((curve u θ φ).z a t)) 0 := by
  have j : Grade b (fun u t => (curve u θ φ).jac a t * ((eta ((curve u θ φ).z a t))^3)⁻¹) 0 :=
    Grade.flat (by norm_num : (0:ℝ)≤3) (fun _ _ _ ht => jac h a ht)
  have f := j.zeroMul ((damp h a he).zeroMul
    ((Grade.fixed b (I*MWZ.sign a)).zeroMul (coupling h p a S)))
  simpa only [entry,volumeTerm,mul_assoc] using f

omit h in
lemma Grade.prefix {f g : Entry} {d : ℝ} (hf : Grade b f 0) (hg : Grade b g d) :
    Grade b (fun w t => f w t*g w t) d := by simpa only [zero_add] using hf.mul hg

lemma lamp (i : Vec) (l : Bool) (hi : 0<mag i) :
    Grade b (entry θ φ a (LogPlane.lamp a i l)) (energy θ (mag i)) := by
  let c := fun z => if l then (mag i:ℂ)^2 * eta z else 1+I*mag i*(Dyson.branchSign a*eta z)
  have j : Grade b (entry θ φ a c) 0 := by
    cases l
    · exact (Grade.fixed _ _).add ((Grade.fixed _ _).zeroMul ((Grade.fixed _ _).zeroMul (etaGrade a)))
    · exact (Grade.fixed _ _).zeroMul (etaGrade a)
  exact j.prefix ((Grade.fixed _ _).prefix (external h a i hi))

def vertex (θ φ : ℝ) (a : Bool) (F : SourceFn) : Entry := fun w t => node (curve w θ φ) a F t
variable (p : Model) (q : Bool) {i j : Vec}
lemma pairG (he : 0≤e) (hi : 0<mag i) (hj : 0<mag j) (x : Option Bool) :
    Grade b (vertex θ φ a (pair p a e q i j x)) (energy θ (mag i)+energy θ (mag j)) := by
  have s := (source (b:=b) h a p (.charged q x i j) he).prefix
    (((Grade.fixed b 2).prefix (lamp h a i (timeFlag x) hi)).mul (lamp h a j (timeFlag x) hj))
  unfold vertex
  simpa only [entry,node,LogPlane.pair,mul_assoc] using s
lemma centerG (he : 0≤e) (hi : 0<mag i) :
    Grade b (vertex θ φ a (center p a e i)) (energy θ (mag i)) := by
  unfold vertex
  simpa only [entry,node,LogPlane.center,mul_assoc] using
    (source (b:=b) h a p .current he).prefix (lamp h a i true hi)
lemma mixG (he : 0≤e) (hi : 0<mag i) (y : Bool) :
    Grade b (vertex θ φ a (LogPlane.mix p a e q i y)) (energy θ (mag i)) := by
  unfold vertex
  simpa only [entry,node,LogPlane.mix,mul_assoc] using
    (source (b:=b) h a p (.mixing q y) he).prefix (lamp h a i y hi)
end MWZ.Pure
