module
public import MWZ.OrdersWindowTerms
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox MWZ.ExchangePinch Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom} {F : Bool → Wave} {w : Cutoffs}

def ReferenceValue (p : Model) (c : Bool) (r t : ℝ) (j : Vec) (v : ℝ) :=
  Stable (fun w => ∫ x in w.a..w.b, cost p c v (W r v (source p c r t j) x))
    (limit p c r t j v)

theorem base {p : Model} {P : Bool → Wave} {r t v : ℝ} {i : Vec}
    (hp : Physical p P) (ha : p.α≠0) (c : Bool) (hr : 0<r) (ht : 0<t)
    (hi : 0<mag i) (hs : r<t+mag i) (hv : v^2=p.m^2) :
    ReferenceValue p c r t i v := by
  let F := source p c r t i
  let B := factor p c * Triad.factor p v / (-2*Δ v)
  have u := setup hp ha c hr ht hi hs
  have w : Reg (W r v F) := (rightReg r v true ((u.loc true).regular true 0)).sub
    (rightReg r v false ((u.loc false).regular false 0))
  have j (e : ℝ) (he : 0<e) : IntegrableOn (fun x => InIn.damping e (-x) * W r v F x) (Iio 0) :=
    charged_weighted_int hp ha c hr ht hi v he
  unfold ReferenceValue
  apply strong
  · simp only [cost_eq]
    exact continuousOn_const.mul w
  · intro e he
    simp only [cost_eq]
    apply ((j e he).const_mul B).congr
    filter_upwards with x
    change B*(InIn.damping e (-x) * W r v F x) = InIn.damping e (-x)*(B*W r v F x)
    ring
  exact ExchangePinch.read hp ha c hr ht hi hs hv

section
variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (hv : v^2=p.m^2)
include h hp ha sh hv

lemma referenceB (j : ReferenceValue p false r t (K 1) v) :
    Stable (Attach.integralB p (f 0) K v) (Attach.norm p * limit p false r t (K 1) v) := by
  apply Stable.congr (Stable.scale j (Attach.norm p))
  intro w hw
  let V := BD.Schlafli.vacuum sh.pr (Attach.nz hv)
  have ve : V.u = BD.Schlafli.mode r v := rfl
  have reg (b : Bool) : Reg (Attach.sourceB p r t i b) := src_reg p b
  have e (a : Bool) (x) (hx : x<0) := Attach.collapse hv hw sh.S V ve reg a x
    (Attach.current p r a x * Attach.wave p v x) (W := Attach.rawTermB p (f 0) K v a x)
    (fun b _ hy => Attach.densityB h hp ha hv sh a b hx hy)
  have l : Attach.integralB p (f 0) K v w =
      (Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l)) *
      Triangle.outerValue w V (Attach.sourceB p r t i true) (Attach.sourceB p r t i false) := by
    apply Attach.sweep_eq V (Attach.nz hv) hw reg
    intro a x hx
    rw [e a x hx,Attach.current,Attach.wave]
    ring
  rw [l]
  rw [show source p false r t (K 1) = Attach.sourceB p r t i from by rw [← sh.U];rfl]
  rw [window_cost p false V (Attach.nz hv) hw reg]
  simp only [Attach.norm,ExchangePinch.factor,bFactor,Bool.false_eq_true,ite_false,MWZ.sign,ite_true]
  have hn := ofReal_ne_zero.mpr ha
  have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
  field_simp


end
def Change (p : Model) (r t : ℝ) (j : Vec) (V : Vacuum i v) :=
  ∀ a : Bool, Stable (fun w => ∫ x in w.a..w.b, pin p r t j V a w x) 0

lemma joined (hp : Physical p P) (ha : p.α≠0) (hv : v^2=p.m^2)
    (hr : 0<r) (ht : 0<t) (hj : 0<mag j)
    (V : Vacuum i v) (J : Vacuum r v)
    (l : ReferenceValue p true r t j v) (b : Change p r t j V) :
    Stable (fun w => Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l^2) *
      Triangle.outerValue w J (Attach.sourceC p V w t true) (Attach.sourceC p V w t false))
      (Attach.norm p * limit p true r t j v) := by
  let C := cost p true v 1
  have d := (Stable.add l ((b true).scale C)).add ((b false).scale (-C))
  rw [mul_zero,mul_zero,add_zero,add_zero] at d
  apply Stable.congr (d.scale (Attach.norm p))
  intro w hw
  have reg (a : Bool) : Reg (Attach.sourceC p V w t a) :=
    (cvel (Dyson.leg _ _).cv).mul (ExchangeSurface.line_reg ha hv V a w)
  have act := (product_bound_end hp true hr ht hj).1
  have g (a : Bool) := rightReg r v a (act a)
  have f (a : Bool) := rightReg r v a (reg a)
  have m (a : Bool) : Reg (pin p r t j V a w) := by
    apply ((continuousOn_const (c:=pref p) |>.mul (f a)).sub (g a)).congr
    exact fun x _ => pin_eq _ _ _ _ _ _ _ _
  have z : Reg (fun x => cost p true v (W r v (source p true r t j) x)) :=
    continuousOn_const.mul (((g true).sub (g false)).neg.div_const _)
  have l₁ := (z.mono (InIn.negInterval w.ha w.hb)).intervalIntegrable (μ:=volume)
  have l₂ (a) := ((m a).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable (μ:=volume)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add l₁ ((l₂ true).const_mul C),
    ← intervalIntegral.integral_const_mul (-C),
    ← intervalIntegral.integral_add (l₁.add ((l₂ true).const_mul C)) ((l₂ false).const_mul (-C))]
  have z' : Attach.norm p * pref p * (ExchangePinch.factor p true * Triad.factor p v) =
      Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l^2) := by
    simp only [Attach.norm,pref,ExchangePinch.factor,cFactor,MWZ.sign,ite_true]
    have hn := ofReal_ne_zero.mpr ha
    have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
    field_simp
  rw [← z',mul_assoc (Attach.norm p * pref p),← window_cost p true J (Attach.nz hv) hw reg,
    mul_assoc (Attach.norm p) (pref p),← intervalIntegral.integral_const_mul (pref p)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [pin_eq,C,cost,W,Bulk.pinch]
  ring

end MWZ.Orders.Windowed
