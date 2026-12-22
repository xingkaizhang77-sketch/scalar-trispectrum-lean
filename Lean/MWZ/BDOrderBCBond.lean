module
public import MWZ.BDOrderBCFourthSignal
public import MWZ.SwitchingTerminal
/-! Match the ordered primitive to the actual complex-time propagator
and contour Jacobian. The two branch paths have opposite tilts at T
and meet at the same real upper endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open QFT.InIn
variable {p : Model} {k t : ℝ} {w : Cutoffs} {S : Bool → Hol}

def sloped (w : Cutoffs) (θ : ℝ) := Sector.ray w (θ / (1-w.b/w.a))
lemma endPoint (w : Cutoffs) (θ : ℝ) (a : Bool) :
    (sloped w θ).z a w.b = LogPlane.edge w.b := by
  simp [sloped,Sector.ray,w.hb.ne]
lemma startPoint (hw : w.a<w.b) (θ : ℝ) (a : Bool) :
    (sloped w θ).z a w.a = pt a (Real.log (-w.a)) θ := by
  have b := (div_lt_iff_of_neg w.ha).mpr (show 1*w.a<w.b from by simpa)
  have n := ofReal_ne_zero.mpr (sub_pos.mpr b).ne'
  simp only [sloped,Sector.ray,coord,LogPlane.edge,dir,tangent,ofReal_div]
  field_simp

lemma contour_curve (hw : w.a<w.b) (θ : ℝ) (a : Bool) (df : Differentiable ℂ F) :
    contour a F θ w.a w.b =
    ∫ x, (sloped w θ).jac a x * vol F ((sloped w θ).z a x) ∂window w := by
  have d : Differentiable ℂ (vol F) := (etaBound a).diff.mul df
  rw [contour_eq d,(sloped w θ).eval a hw.le d,endPoint,startPoint hw]

lemma same_deriv (h : ∀ z, HasDerivAt F 0 z) (z : ℂ) : F z=F 0 := by
  have v (t : ℝ) : HasDerivAt (fun t : ℝ => F (t*z)) 0 t := by
    simpa using! (h _).comp t ((dreal t).mul_const z)
  simpa using is_const_of_deriv_eq_zero (fun t => (v t).differentiableAt)
    (fun t => (v t).deriv) (1:ℝ) 0

lemma primitive_affine (df : Differentiable ℂ F) (z : ℂ) :
    F z = prim (deriv F) z + F 0 := by
  have e (z) : HasDerivAt (fun z => F z - prim (deriv F) z) 0 z := by
    simpa using! ((df z).hasDerivAt.sub (primitive df.deriv z))
  have h := same_deriv e z
  rw [LogPlane.zero df.deriv,sub_zero] at h
  exact (sub_eq_iff_eq_add'.mp h)

lemma prim_multiple (df : Differentiable ℂ F) (c : ℂ) :
    prim (fun z => c * F z) = fun z => c * prim F z := by
  have b : Differentiable ℂ (fun z => c * prim F z) :=
    fun z => ((primitive df z).const_mul c).differentiableAt
  have d : deriv (fun z => c * prim F z) = fun z => c * F z :=
    funext fun z => ((primitive df z).const_mul c).deriv
  funext z
  have h := primitive_affine b z
  rw [d,LogPlane.zero df,mul_zero,add_zero] at h
  exact h.symm

def vol4 (F : Hol) (z : ℂ) := eta z * F z / (eta z)^4
lemma vol4_diff (h : Differentiable ℂ F) : Differentiable ℂ (vol4 F) :=
  ((etaBound true).diff.mul h).div ((etaBound true).diff.pow 4)
    (fun z => pow_ne_zero 4 (neg_ne_zero.mpr (exp_ne_zero z)))

lemma enter (d : Differentiable ℂ G) (f : Differentiable ℂ F) (c : ℂ) :
    prim (vol (weight (fun z => c*G z) F)) = fun z => c*prim (fun x => vol4 F x*G x) z := by
  rw [←prim_multiple (F:=fun x => vol4 F x * G x) ((vol4_diff f).mul d) c]
  congr 1
  funext z
  simp only [vol,weight,vol4]
  ring

lemma enter₀ (d : Differentiable ℂ G) (f : Differentiable ℂ F) :
    prim (vol (weight G F)) = prim (fun x => vol4 F x*G x) := by
  simpa only [one_mul] using enter d f 1

def nodeBD (p : Model) (k : ℝ) (a b : Bool) (S : Bool → Hol) (θ T x : ℝ) :=
  answer a b k p.m (vol4 (S b)) (pt b (Real.log (-T)) θ) (LogPlane.edge x)

lemma ordered_kernel (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (θ T b : ℝ) (z : ℂ) :
    ordered p k a S θ T b z =
      I * nodeBD p k a true S θ T b z - I * nodeBD p k a false S θ T b z := by
  have j := (other_mode p a hk).grade
  have d : Differentiable ℂ (vol (weight (large p a k) (S (!a)))) :=
    (etaBound false).diff.mul ((j.diff.mul (df _)).div ((etaBound false).diff.pow 4)
      (fun z => pow_ne_zero 4 (neg_ne_zero.mpr (exp_ne_zero z))))
  have u := pos_diff k p.m
  have v := neg_diff k p.m
  rw [ordered,contour_eq d]
  have lf : large p false k = fun z => (-I)*LogPlane.neg k p.m z := by funext; simp [large]
  have lt : large p true k = LogPlane.pos k p.m := rfl
  have sf : small p false k = LogPlane.pos k p.m := rfl
  have st : small p true k = fun z => I*LogPlane.neg k p.m z := rfl
  cases a <;> simp only [nodeBD,answer,part,propagator,outgoing,incoming,
    Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,lf,lt,sf,st]
  all_goals
    simp only [enter₀ u (df false),enter₀ u (df true),
      enter v (df false) (-I),enter v (df true) (-I),enter v (df true) I]
    ring

lemma node_exact (p : Model) (k : ℝ) (a b : Bool) (df : Differentiable ℂ (S b))
    (hw : w.a<w.b) (ht : t ∈ Icc w.a w.b) (θ : ℝ) :
    nodeBD p k a b S θ w.a w.b ((sloped w θ).z a t) =
      leaf (sloped w θ) a b k p.m (vol4 (S b)) t := by
  rw [leaf_eval _ _ _ _ _ (vol4_diff df) ht,startPoint hw,endPoint]
  rfl

theorem ordered_exact (p : Model) (hk : 0<k) (a : Bool) (df : ∀ b, Differentiable ℂ (S b))
    (hw : w.a<w.b) (ht : t ∈ Icc w.a w.b) (θ : ℝ) :
    ordered p k a S θ w.a w.b ((sloped w θ).z a t) =
      ∑ b : Bool, I * MWZ.sign b * leaf (sloped w θ) a b k p.m (vol4 (S b)) t := by
  rw [ordered_kernel p hk a df,Fintype.sum_bool,
    node_exact p k a true (df _) hw ht,node_exact p k a false (df _) hw ht]
  simp [MWZ.sign,sub_eq_add_neg]

end MWZ.BDOrderBC
