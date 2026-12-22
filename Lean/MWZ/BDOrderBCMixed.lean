module
public import MWZ.BDOrderBCConnect
/-! Recover the actual branch integrand with a reversed-charge hard
line by contracting the two complex SK kernels. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded MWZ.ExchangeCarrier MWZ.ExchangeSurface MWZ.ExchangeBox
open MWZ.ExchangeSqueezed
variable {p : Model} {P : Bool → Wave} {W Y : Wave} {q R : ℝ} {j : Vec} {K : Mom}
  {g : Action.Grad} {pot f u : Wave}

def rawScale (p : Model) (k : ℝ) := conj (pref p * SoftRetarded.dilation k p.l)
def back (p : Model) (k : ℝ) (a : Bool) (θ x : ℝ) (w : Cutoffs) :=
  (rawScale p k)⁻¹ * conj (pref p * insert p k (!a) (soft p k) θ x w)
def mixed (p : Model) (k q : ℝ) (a : Bool) (Y : Wave) (θ t : ℝ) (w : Cutoffs) :=
  extend Y (pt a (Real.log (-t)) θ) * back p k a θ t w * softInside p q a θ t w

def Attached (p : Model) (k q : ℝ) (a : Bool) (Y W : Wave) :=
  ∀ᶠ θ in pos0, ∀ t<0, Tendsto (mixed p k q a Y θ t)
      endFilter (𝓝 (extend W (pt a (Real.log (-t)) θ)))

variable (hp : Physical p P) (ha : p.α≠0)
include hp ha

lemma back_lift (hi : 0<mag j) (a : Bool) :
    Lift a 0 (fun x => conj (P (!a) (mag j*x))) (fun z =>
      (rawScale p (mag j))⁻¹ * extend (rawLimit p j a) z) := by
  have u := (hard_jet hp ha hi a).lift
  have hm : pref p * SoftRetarded.dilation (mag j) p.l ≠ 0 :=
    mul_ne_zero
      (div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne'))
      (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hi.ne')))
  have h : rawScale p (mag j) ≠ 0 := by simpa [rawScale] using hm
  refine ⟨u.grade.scale _,fun t ht => ?_⟩
  rw [u.real t ht,(line_limit hp hi a ht).2,SoftRetarded.rescale,
    ← mul_assoc,map_mul]
  exact inv_mul_cancel_left₀ h _

lemma back_limit (hi : 0<mag j) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ t<0,
      Tendsto (back p (mag j) a θ t)
        endFilter (𝓝 (extend (fun x => conj (P (!a) (mag j*x))) (pt a (Real.log (-t)) θ))) := by
  rw [(back_lift hp ha hi a).extend_eq]
  filter_upwards [hard_curve hp ha hi a] with θ h
  intro t ht
  exact (h t ht).const_mul _

lemma attach (hi : 0<mag j) (hq : 0<q) (d : Admits a r Y)
    (h : ∀ x<0, Y x * conj (P (!a) (mag j*x)) * Triad.centered p a x q = W x) :
    Attached p (mag j) q a Y W := by
  have u := (d.lift.mul (scaledP hp ha hi a).lift).mul (centered hp ha hq a).lift
  have v := (show Lift a (r+0+0) W _ from
    ⟨u.grade, fun x hx => (u.real x hx).trans (h x hx)⟩).extend_eq
  unfold Attached
  rw [v]
  filter_upwards [back_limit hp ha hi a,center_limit hp ha hq a] with θ b c
  exact fun t ht => ((b t ht).const_mul _).mul (c t ht)

def slopePart (p : Model) (a : Bool) (K : Mom) (n : ℕ) (t : ℝ) :=
  commonE p a K * polyE a K n * exp (ExchangeCarrier.speed a * (mag (K 0)+mag (K 1):ℝ) * t) * (t:ℂ)^n
def lightE (p : Model) (a : Bool) (K : Mom) (t : ℝ) :=
  (slopePart p a K 0 t + slopePart p a K 1 t + slopePart p a K 2 t)/(t:ℂ)^2
def lightU (p : Model) (a : Bool) (i j : Vec) (x : ℝ) :=
  normU p a (mag i) (mag j) * exp (ExchangeCarrier.speed a * mag i * x) / (x:ℂ)^2

variable (h : EOM p g pot f u)
include h

lemma attachedE (l : OpenLegs K q) (hq : 0<q) (a : Bool) :
    Attached p (mag (K 2)) q a (lightE p a K) (wickE p (f 0) K a q 0) := by
  have v (n) : Admits a (-(mag (K 0)+mag (K 1))) (slopePart p a K n) :=
    ((exponential a (add_pos l.l l.m)).scale (commonE p a K * polyE a K n)).rmul (clock_power a n)
  apply attach hp ha l.r hq ((((v 0).add (v 1)).add (v 2)).div_time 2)
  intro x hx
  have ix := innerAt h hp ha hq (K:=K) (l.d none) l.m l.r (l.d (some false))
  have d := SoftRetarded.path_limit.neBot
  have z := ExchangeCarrier.density hp a l.l l.m l.r 0 hx
  rw [eWeight,fromCurrent,Orders.damp_zero,one_mul,Fintype.sum_bool] at z
  have g : lightE p a K x * conj (P (!a) (mag (K 2)*x)) = mixedE p P a K x / (x:ℂ)^2 := by
    simp only [lightE,slopePart,mixedE,pieceE,ExchangeCarrier.feed,Pi.add_apply]
    ring
  unfold lightE at g
  rw [g,z,ExchangeSurface.wickE,Fintype.sum_bool,(endpointE ix _ _ hx).limUnder_eq,
    (endpointE ix _ _ hx).limUnder_eq,Orders.damp_zero]
  ring

lemma attachedU {i j s : ℝ → Vec} (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q))
    (hj : 0<mag (j q)) (a : Bool) :
    Attached p (mag (j q)) q a (lightU p a (i q) (j q)) (surfaceU p (f 0) i j s a q 0) := by
  apply attach hp ha hj hq (((exponential a hi).scale (normU p a (mag (i q)) (mag (j q)))).div_time 2)
  intro x hx
  rw [surface_eq h hp ha c a hq _ hx hi hj,actualU,ExchangeCarrier.leg,Orders.damp_zero,
    one_mul,ExchangeCarrier.speed]
  ring

end MWZ.BDOrderBC
