module
public import MWZ.CommonBCAnchorAll
/-! Direct comparison using the original two charged SK lines
and the centered soft insertion with the same observation surface.
The charge-source leaf is read first. -/
open Complex hiding eta
open Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}
open MWZ.CommonBC
variable {m : ℝ} {j : Vec} {K : Mom} {q : ℝ}

variable {Y M : Bool → Wave} {S : Bool → Hol}
set_option maxHeartbeats 700000

open MWZ.CommonA (corner directLine)
variable {o : Option Bool}

def chargeSource (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (b : ℝ) :=
  force p o.isSome (ExchangeCharged.diagonal K q o) (currentT K o) (K 1) b

def symbolic (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (θ T b : ℝ) (z : ℂ) :=
  connected p K o a z
    (ordered p (ExchangeCharged.diagonal K q o) a (chargeSource p K q o b) θ T b z)
    (subtractLine p q z (directLine p q false a θ T b z))

def slopedKernel (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (θ x : ℝ) (w : Cutoffs) :=
  let z := (sloped w θ).z a x
  connected p K o a z
    (BDOrderBC.insert p (ExchangeCharged.diagonal K q o) a (chargeSource p K q o w.b) θ x w)
    (subtractLine p q z (pref p * BDOrderBC.insert p q a (soft p q) θ x w))

lemma connect_continuous (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) :
    Continuous (fun r : ℂ × ℂ × ℂ => connected p K o a r.1 r.2.1 (subtractLine p q r.1 r.2.2)) := by
  have h (z : ℂ) : (-exp z)^2≠0 := pow_ne_zero _ (neg_ne_zero.mpr (exp_ne_zero _))
  unfold connected subtractLine planeWave eta
  fun_prop (disch:=intro x; exact h x.1)

def Inside (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (θ : ℝ) : Prop :=
  (∀ d b z, Tendsto (fun T => directLine p (mag (K 1)) true d θ T b z)
    atBot (𝓝 (corner p (mag (K 1)) true d b z))) ∧
  (∀ b<0, ∀ z, Tendsto (fun T => symbolic p K q o a θ T b z)
    atBot (𝓝 (native p K q o a b z))) ∧
  ∀ w : Cutoffs, ∀ x≤w.b, Tendsto
    (fun T => slopedKernel p K q o a θ x (Sector.clip w T)) atBot
    (𝓝 (native p K q o a w.b ((Sector.ray w θ).z a x)))

theorem interior (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) : ∀ᶠ θ in pos0, Inside p K q o a θ := by
  have u := ((small_mode p a hq).density (soft_lift p a hq)).grade.time
  have v := ((other_mode p a hq).density (soft_lift p (!a) hq)).grade.time
  have c := (connect_continuous p K q o a)
  filter_upwards [CommonA.corner_limit p l.m true true,CommonA.corner_limit p l.m true false,
    CommonA.corner_limit p hq false a,uniform_charge hp ha (l.d o) (l.tpos o) l.m o.isSome a,
    uniform_line hp ha (ExchangeCharged.diagonal K q o) (l.tpos o) l.m o.isSome a (small_mode p a (l.d o)).grade,
    uniform_line hp ha (ExchangeCharged.diagonal K q o) (l.tpos o) l.m o.isSome (!a) (other_mode p a (l.d o)).grade,
    settled u (by linarith),settled v (by linarith)] with θ t f y z r s j m
  refine ⟨fun d => by cases d; exact f; exact t, ?_,?_⟩
  · intro b hb x
    exact c.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=x)).prodMk_nhds ((z b hb x).prodMk_nhds (y b x)))
  intro w x hx
  have H := moving_order (l.d o) (fun d => (force_lift hp ha (ExchangeCharged.diagonal K q o)
    (l.tpos o) l.m o.isSome w.hb d).1) p a w hx θ (r _ w.hb) (s _ w.hb)
  have G := moving_order hq (fun d => soft_lift p d hq) p a w hx θ j m
  exact c.continuousAt.tendsto.comp ((moving w a x θ).prodMk_nhds
    (H.prodMk_nhds (G.const_mul (pref p))))

structure Anchored (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Prop where
  interior : ∀ᶠ θ in pos0, Inside p K q o a θ
  physical : Rel (CommonOuter.cut (commonCurrent p K q o a))
      (fun θ w => contour a (native p K q o a w.2) θ w.1 w.2)
  diff : ∀ b<0, Differentiable ℂ (native p K q o a b)
  real : ∀ b<0, ∀ e, ∀ x≤b, commonCurrent p K q o a e b x =
      damping e (-x) * native p K q o a b (LogPlane.edge x)
  unique : ∀ b<0, ∀ H : Hol, Differentiable ℂ H →
    (∀ e>0, ∀ x≤b, commonCurrent p K q o a e b x = damping e (-x) * H (LogPlane.edge x)) →
    H=native p K q o a b
  curve : ∀ (w : Cutoffs), w.a<w.b → ∀ θ, contour a (native p K q o a w.b) θ w.a w.b =
    ∫ x, (sloped w θ).jac a x * vol (native p K q o a w.b) ((sloped w θ).z a x) ∂window w

theorem verified (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) : Anchored p K q o a := by
  have d := fun (_b : ℝ) (hb : _b<0) => native_diff hp ha l hq o a hb
  have y := fun (_b : ℝ) (hb : _b<0) e _x (hx : _x≤_b) => native_real hp ha l hq o a e hx hb
  exact ⟨interior hp ha l hq o a, physical hp ha l hq o a,d,y,fun b hb H g h =>
    edge_unique hb g (d b hb) (fun e he x hx => (h e he x hx).symm.trans (y b hb e x hx)),
    fun w hw θ => contour_curve hw θ a (d w.b w.hb)⟩

end MWZ.CommonRay
