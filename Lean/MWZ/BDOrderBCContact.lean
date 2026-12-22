module
public import MWZ.BDOrderBCBond
/-! The contact term and upper matching follow from the actual
Wronskian of each continued mode. No endpoint condition on the
solution of the inhomogeneous equation is postulated. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.Switching (eqOp)
variable {p : Model} {k : ℝ} {w : Cutoffs} {S : Bool → Hol}

lemma node_der (p : Model) (k : ℝ) (a b : Bool) (df : Differentiable ℂ (S b))
    (θ T t : ℝ) : Differentiable ℂ (nodeBD p k a b S θ T t) :=
  answer_diff _ _ _ _ (vol4_diff df) _ _

lemma node_jump (p : Model) (hk : 0<k) (a b : Bool) (df : Differentiable ℂ (S b))
    (θ T t : ℝ) (z : ℂ) :
    eqOp (LogPlane.V k p.m) (nodeBD p k a b S θ T t) z =
      if a=b then -I*MWZ.sign a*S a z else 0 := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have hn : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero z)
  rw [nodeBD,Switching.answer_eq hk hm (vol4_diff df)]
  by_cases h : a=b
  · subst b
    simp only [↓reduceIte,vol4]
    field_simp
  · simp [h]

lemma node_seam (p : Model) (k : ℝ) (a b : Bool) (df : Differentiable ℂ (S b))
    (hw : w.a<w.b) (θ : ℝ) :
    let Z i := nodeBD p k i b S θ w.a w.b
    Z a (LogPlane.edge w.b) = Z (!a) (LogPlane.edge w.b) ∧
    deriv (Z a) (LogPlane.edge w.b) = deriv (Z (!a)) (LogPlane.edge w.b) := by
  let f : SourceFn := ⟨_,vol4_diff df⟩
  have h := Switching.terminal (sloped w θ) a b k p.m hw.le f
  have j := Switching.terminal (sloped w θ) (!a) b k p.m hw.le f
  simp only [startPoint hw,endPoint] at h j
  exact ⟨h.1.trans j.1.symm,h.2.trans j.2.symm⟩

lemma linear_op (f : Differentiable ℂ F) (g : Differentiable ℂ G)
    (A B : ℂ) (M : Hol) (z : ℂ) :
    eqOp M (fun z => A * F z + B * G z) z =
      A * eqOp M F z + B * eqOp M G z := by
  have d {U V : Hol} (u : Differentiable ℂ U) (v : Differentiable ℂ V) :
      deriv (fun z => A * U z + B * V z) = fun z => A * deriv U z + B * deriv V z :=
    funext fun z => (((u z).hasDerivAt.const_mul A).add ((v z).hasDerivAt.const_mul B)).deriv
  simp only [eqOp,d f g,d f.deriv g.deriv]
  ring

lemma order_formula (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (θ T t : ℝ) :
    ordered p k a S θ T t = fun z =>
      I * nodeBD p k a true S θ T t z + (-I) * nodeBD p k a false S θ T t z := by
  funext z
  rw [ordered_kernel p hk a df,neg_mul,sub_eq_add_neg]

lemma order_der (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (θ T t : ℝ) :
    Differentiable ℂ (ordered p k a S θ T t) := by
  rw [order_formula p hk a df]
  exact ((node_der p k a true (df _) _ _ _).const_mul _).add
    ((node_der p k a false (df _) _ _ _).const_mul _)

lemma order_driven (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (θ T t : ℝ) (z : ℂ) :
    eqOp (LogPlane.V k p.m) (ordered p k a S θ T t) z = S a z := by
  rw [order_formula p hk a df,linear_op (node_der p k a true (df _) _ _ _)
    (node_der p k a false (df _) _ _ _),node_jump p hk a true (df _),node_jump p hk a false (df _)]
  cases a <;> simp [MWZ.sign,←mul_assoc]

lemma order_seam (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (hw : w.a<w.b) (θ : ℝ) :
    let Z i := ordered p k i S θ w.a w.b
    Z a (LogPlane.edge w.b) = Z (!a) (LogPlane.edge w.b) ∧
    deriv (Z a) (LogPlane.edge w.b) = deriv (Z (!a)) (LogPlane.edge w.b) := by
  have d i : deriv (ordered p k i S θ w.a w.b) = fun z =>
      I * deriv (nodeBD p k i true S θ w.a w.b) z + (-I)*deriv (nodeBD p k i false S θ w.a w.b) z := by
    rw [order_formula p hk i df]
    funext z
    exact ((((node_der p k i true (df _) _ _ _ z).hasDerivAt.const_mul I).add
      ((node_der p k i false (df _) _ _ _ z).hasDerivAt.const_mul (-I))).deriv)
  have u b := node_seam p k a b (df b) hw θ
  dsimp only at u ⊢
  rw [d a,d (!a),order_formula p hk a df,order_formula p hk (!a) df]
  dsimp only
  rw [(u true).1,(u true).2,(u false).1,(u false).2]
  exact ⟨rfl,rfl⟩

lemma homogeneous (p : Model) (hk : 0<k) (a : Bool) (L R : ℂ) (z : ℂ) :
    eqOp (LogPlane.V k p.m) (fun z => L * large p a k z + R * small p a k z) z = 0 := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  have j (L R : ℂ) : eqOp (LogPlane.V k p.m) (fun z =>
      L*LogPlane.pos k p.m z + R*LogPlane.neg k p.m z) z = 0 := by
    rw [linear_op (pos_diff k p.m) (neg_diff k p.m)]
    simp only [eqOp,(Switching.pos_ode hk hm z).deriv,(Switching.neg_ode hk hm z).deriv]
    ring
  cases a
  · rw [show (fun z => L*large p false k z + R*small p false k z) =
        fun z => R*LogPlane.pos k p.m z + (-L*I)*LogPlane.neg k p.m z by
          funext; simp [large,small];ring]
    exact j _ _
  rw [show (fun z => L*large p true k z + R*small p true k z) =
      fun z => L*LogPlane.pos k p.m z + (R*I)*LogPlane.neg k p.m z by
        funext; simp [large,small];ring]
  exact j _ _

theorem green_driven (p : Model) (hk : 0<k) (a : Bool)
    (df : ∀ b, Differentiable ℂ (S b)) (B z : ℂ) :
    eqOp (LogPlane.V k p.m) (green p k a S B) z = S a z := by
  let L := prim (incoming p k a S) (pt a (Real.log (-(-1))) 0) - bd a (incoming p k a S)
  let R := B + bd (!a) (outgoing p k a (!a) S) - prim (outgoing p k a a S) (LogPlane.edge (-1)) +
    contour (!a) (weight (large p a k) (S (!a))) 0 (-1) (-1)
  let H := fun z => L * large p a k z + R * small p a k z
  have h : Differentiable ℂ H :=
    (((large_mode p a hk).grade.diff).const_mul _).add (((small_mode p a hk).grade.diff).const_mul _)
  have j : green p k a S B = fun z => 1 * ordered p k a S 0 (-1) (-1) z + 1 * H z := by
    funext x
    simp only [green,tail,H,L,R,ordered];ring
  rw [j,linear_op (order_der p hk a df _ _ _) h,order_driven p hk a df]
  rw [show eqOp (LogPlane.V k p.m) H z = 0 from homogeneous p hk a L R z]
  ring

end MWZ.BDOrderBC
