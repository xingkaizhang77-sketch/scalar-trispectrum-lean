module
public import MWZ.BDOrderBCThirdSignal
/-! Single external soft leg. The charged momentum h is kept distinct
from the single-leg energy r. The only additional inequalities below
are open conditions subsequently deduced along the physical path. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External MWZ.ExchangeCarrier MWZ.ExchangeSurface MWZ.ExchangeBox
open MWZ.ExchangeCharged MWZ.ExchangeAbel
open MWZ.Attach (cycle)
variable {p : Model} {P : Bool → Wave} {q : ℝ} {K : Mom}
  {g : Action.Grad} {pot f u : Wave}

def plainD (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) * Boxes.dTerm p B K ![a] ![x] q
def directD (p : Model) (B : ℂ) (K : Mom) (q : ℝ) :=
  pair (plainD p B K q) (common p (ExchangeDirect.constantAt K) q)
def neutralE (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) :=
  one a (wickE p B K a q 0)
def current (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) :=
  one a (Orders.B.kernel p K q o a 0)

def Inner (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) :=
  let k := ExchangeCharged.diagonal K q o
  let t := currentT K o
  let W := ExchangeCharged.source p o.isSome k t (K 1)
  Response p k a (fun b => extend (W b)) 1 (ExchangeCharged.hard p k a W) (max 0 (k+-t))

structure AtPoint (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  inner : ∀ o a, Inner p K q o a
  currents : ∀ o a, Compared (Orders.B.outer p K q o a) (current p K q o a)
    (limUnder pos0 (unexpanded p a (ExchangeCharged.physical p (fun _ => K) o a) q))
  other : ∀ a, Compared (Orders.B.neutral p B K q a) (neutralE p B K q a)
    (limUnder pos0 (readE p B (fun _ => K) a q))

structure Fourth (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  first : AtPoint p B K q
  second : AtPoint p B (cycle K) q
  third : AtPoint p B (cycle (cycle K)) q
  direct : Compared (fun e => ExchangeDirect.partialD p B (fun _ => cycle (cycle K)) e q)
    (directD p B (cycle (cycle K)) q)
    (limUnder pos0 (fun e => ExchangeDirect.released p B (fun _ => cycle (cycle K)) e q))

structure OpenLegs (K : Mom) (q : ℝ) : Prop where
  l : 0<mag (K 0)
  m : 0<mag (K 1)
  r : 0<mag (K 2)
  d : ∀ o, 0<ExchangeCharged.diagonal K q o
  ineq : ∀ o, ExchangeCharged.diagonal K q o < currentT K o + mag (K 1)
  out : ∀ o, ExchangeCharged.diagonal K q o < currentR K o + currentT K o

lemma OpenLegs.rpos (l : OpenLegs K q) (o : Option Bool) :
    0<currentR K o := by unfold currentR;split;exact l.r;exact l.l
lemma OpenLegs.tpos (l : OpenLegs K q) (o : Option Bool) :
    0<currentT K o := by unfold currentT;split;exact l.l;exact l.r

lemma clock_power (a : Bool) (n : ℕ) :
    Admits a 0 (fun t => (t:ℂ)^n) := by
  induction n with
  | zero => simpa using number a 1
  | succ n ih => simpa only [pow_succ] using ih.rmul (time a)

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (l : OpenLegs K q)
  (hq : 0<q)

include hp ha l in
lemma inner (o : Option Bool) (a : Bool) : Inner p K q o a := by
  obtain ⟨S,t,e⟩ := charged hp ha o.isSome a (l.d o) (l.tpos o) l.m (l.ineq o)
  unfold Inner
  dsimp only
  simp_rw [(t _).extend_eq]
  exact e

include hp ha l hq in
lemma current_lift (o : Option Bool) (a : Bool) :
    Admits a (-currentR K o + max 0 (ExchangeCharged.diagonal K q o + -currentT K o))
      (Orders.B.kernel p K q o a 0) := by
  have v := inner hp ha l o a
  unfold Inner at v
  dsimp only at v
  apply (((((exponential a (l.rpos o)).mul v.admits).scale
    (amplitude p o.isSome a (currentR K o))).div_time 2).rmul (centered hp ha hq a)).congr
  intro x _
  rw [Orders.B.kernel,ExchangeCharged.physical,ExchangeCharged.weight,Orders.damp_zero,one_mul]

include h hp ha l hq in
lemma neutral_lift (a : Bool) :
    Admits a (-(mag (K 0)+mag (K 1))) (wickE p (f 0) K a q 0) := by
  have j (n : ℕ) : Admits a (-(mag (K 0)+mag (K 1))) (pieceE p P a K n) :=
    ((((exponential a (add_pos l.l l.m)).scale (commonE p a K * polyE a K n)).rmul
      (scaledP hp ha l.r a)).rmul (clock_power a n))
  apply (((((j 0).add (j 1)).add (j 2)).div_time 2).rmul (centered hp ha hq a)).congr
  intro x hx
  have ix := innerAt h hp ha hq (K:=K) (l.d none) l.m l.r (l.d (some false))
  have := SoftRetarded.path_limit.neBot
  change mixedE p P a K x / (x:ℂ)^2 * _ = _
  have v := ExchangeCarrier.density hp a l.l l.m l.r 0 hx
  rw [eWeight,fromCurrent,Orders.damp_zero,one_mul,Fintype.sum_bool] at v
  rw [v,ExchangeSurface.wickE,Fintype.sum_bool,(endpointE ix _ _ hx).limUnder_eq,(endpointE ix _ _ hx).limUnder_eq,
    Orders.damp_zero]
  ring

include h hp ha l hq in
lemma directD_lift (a : Bool) :
    Admits a (-mag (K 0)+ -mag (K 1)+ -mag (K 2)) (plainD p (f 0) K q a) := by
  have i : ExchangeDirect.inputs K (mag (K 0)) (mag (K 1)) (mag (K 2)) :=
    ⟨rfl,rfl,rfl,l.l,l.m,l.r⟩
  have v := (((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
    (((light_f a l.l).mul (light_f a l.m)).mul (light_f a l.r))).rmul (centered hp ha hq a)
  apply (v.div_time 4).congr
  intro x hx
  rw [plainD,mul_assoc _ ((p.Λ:ℂ)^3/p.α),ExchangeDirect.d_at h hp ha i a hx hq,
    ExchangeDirect.externalWeight]
  ring

include h hp ha l hq in
lemma here (c : Orders.B.All p (f 0) K q) : AtPoint p (f 0) K q := by
  refine ⟨inner hp ha l,fun o a => one_result (current_lift hp ha l hq o a) ?_ ?_ (c.currents o a).2,
    fun a => one_result (neutral_lift h hp ha l hq a) (neg_lt_zero.mpr (add_pos l.l l.m)) ?_ (c.other a)⟩
  · have b : max 0 (ExchangeCharged.diagonal K q o + -currentT K o) < currentR K o :=
      max_lt (l.rpos o) (by linarith [l.out o])
    linarith
  · intro e T b _ _
    unfold Orders.B.outer
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Orders.B.kernel,ExchangeCharged.physical,ExchangeCharged.weight,Orders.damp_zero,one_mul]
    ring
  intro e T b _ _
  unfold Orders.B.neutral
  apply intervalIntegral.integral_congr
  intro x _
  simp only [ExchangeSurface.wickE,Orders.damp_zero,one_mul]
  ring

include h hp ha l hq in
lemma fourth (s : OpenLegs (cycle K) q) (t : OpenLegs (cycle (cycle K)) q)
    (c : Orders.B.Inspection p (f 0) K q) : Fourth p (f 0) K q := by
  refine ⟨here h hp ha l hq c.first,here h hp ha s hq c.second,here h hp ha t hq c.third,
    pair_result (C:=common p (ExchangeDirect.constantAt (cycle (cycle K))) q)
      (directD_lift h hp ha t hq) (by linarith [t.l,t.m,t.r]) ?_ c.direct⟩
  intro e T b _ _
  unfold ExchangeDirect.partialD ExchangeDirect.subtract common
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold ExchangeDirect.original plainD
  ring
end MWZ.BDOrderBC
