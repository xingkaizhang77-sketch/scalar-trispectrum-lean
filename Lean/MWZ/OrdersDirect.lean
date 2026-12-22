module
public import MWZ.OrdersRule
public import MWZ.ExchangeDirectSplit
public import MWZ.ExchangeArmFP

/-! Keep both SK branches and the same finite subtraction at each
positive physical momentum. The logarithmic reference need not vanish. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Triad MWZ.Window MWZ.External MWZ.ExchangeDirect
variable {p : Model} {P : Bool → Wave} {q : ℝ}
  {g : Action.Grad} {pot f u : Wave} {K : Mom}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)

lemma damp_zero (t : ℝ) : damping 0 t = 1 := by simp [damping]

include hp ha in
theorem logarithmic {W : ℝ → Wave} {B L : ℂ}
    (hq : 0<q) (d : ∀ e t : ℝ, t<0 → W e t = damping e (-t)*W 0 t)
    (a : ∀ e : ℝ, 0<e → IntegrableOn (fun t => W e t + B * ExchangeReference.ref p q t) (Iio 0))
    (v : Tendsto (fun e => limUnder Tilt.ends (subtract p (W e) B q)) pos0 (𝓝 L)) :
    Proven (fun e => subtract p (W e) B q) L := by
  have b : Bulk.Reg (ExchangeReference.ref p q) := by
    apply ((continuousOn_const (c := ExchangeReference.factor p q * (q:ℂ))).mul
      ((ExchangeReference.reg hp ha).comp (show ContinuousOn (fun t => q*t) (Iio 0) by fun_prop)
        (fun _ ht => mul_neg_of_pos_of_neg hq ht))).congr
    intro t ht
    exact ExchangeReference.weight hp ht hq
  have m := Test.of_corrected (R:=fun t => B*ExchangeReference.ref p q t) d a
    (fun _ _ ht hr => ((b.mono (negInterval ht hr)).intervalIntegrable).const_mul _)
  refine switched (C:=fun r => B * (ExchangeReference.factor p q *
    ExchangeReference.residue p * Real.log (-r))) m ?_ v
  intro e he
  have w := release (W:=W e) (L:=B) hp ha hq (a e he)
  rw [w.limUnder_eq]
  exact w

include h hp ha in
theorem appendixD (hq : 0<q) (r : 0<mag (K 0)) (t : 0<mag (K 1)) (y : 0<mag (K 2))
    (z : Tendsto (fun e => released p (f 0) (fun _ => K) e q) pos0
      (𝓝 (limUnder pos0 (fun e => released p (f 0) (fun _ => K) e q)))) :
    Proven (fun e => partialD p (f 0) (fun _ => K) e q)
      (limUnder pos0 (fun e => released p (f 0) (fun _ => K) e q)) := by
  have k : inputs K (mag (K 0)) (mag (K 1)) (mag (K 2)) := ⟨rfl,rfl,rfl,r,t,y⟩
  refine logarithmic (W:=fun e => ExchangeDirect.original p (f 0) K e q) (B:=constantAt K)
    hp ha hq ?_ ?_ z
  · intro e x _
    simp only [ExchangeDirect.original,damp_zero,one_mul,mul_assoc]
  intro e he
  have m (a : Bool) : Measured p a p.m (ExchangeDirect.kernel p (fun _ => K) a q e) :=
    directB hp ha rfl a he
  apply (((m false).1 q hq).add ((m true).1 q hq)).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  exact (regulated_eq h hp ha (e:=e) k hx hq).symm

open MWZ.ExchangeArm MWZ.ExchangeSqueezed
variable {i j s : ℝ → Vec} {R : ℝ}

include h hp ha in
theorem appendixC (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q))
    (z : Tendsto (fun e => readC p (f 0) i j s e q) pos0
      (𝓝 (limUnder pos0 (fun e => readC p (f 0) i j s e q)))) :
    Proven (fun e => partialC p (f 0) i j s e q)
      (limUnder pos0 (fun e => readC p (f 0) i j s e q)) := by
  refine logarithmic (W:=fun e => originalC p (f 0) i j s e q)
    (B:=normC (i q) (j q)) hp ha hq ?_ ?_ z
  · intro e x _
    simp only [originalC,damp_zero,one_mul,mul_assoc]
  intro e he
  have d (a : Bool) : IntegrableOn (moment p (mag (i q)) (mag (j q)) a e q) (Iio 0) :=
    (directC hp ha rfl a he).1 q hq
  apply ((d false).add (d true)).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [originalC,physicalT_eq h c _ _ _ hq,physicalT_eq h c _ _ _ hq]
  exact (ExchangeArm.raw_eq h hp ha hi hj hx hq).symm
end MWZ.Orders
