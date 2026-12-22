module
public import MWZ.BDOrderBCMixed
/-! Direct diagrams, including the derivative vertex. Only the signed
physical branch combination is used for the non-derivative finite part. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded MWZ.ExchangeSqueezed MWZ.ExchangeArm MWZ.ExchangeGradient
variable {p : Model} {P : Bool → Wave} {W Y : Wave} {q R : ℝ} {K : Mom}
  {g : Action.Grad} {pot f u : Wave} {i j s : ℝ → Vec}

def lightD (p : Model) (a : Bool) (K : Mom) (x : ℝ) :=
  -MWZ.sign a * Bulk.power (ix p.l) x *
    ((Dyson.leg (mag (K 0)) a).f x * (Dyson.leg (mag (K 1)) a).f x *
      (Dyson.leg (mag (K 2)) a).f x)
def lightC (p : Model) (a : Bool) (i j : Vec) (x : ℝ) :=
  -MWZ.sign a * Bulk.power (ix p.l) x *
    ((Dyson.leg (mag i) a).f x * (Dyson.leg (mag j) a).f x)
def lightG (p : Model) (a : Bool) (i j : Vec) (x : ℝ) :=
  (MWZ.sign a * coupling p) * Bulk.power (ix p.l) x *
    Bulk.cross (Dyson.leg (mag i) a) (Dyson.leg (mag j) a) (scalar i j) x

def Direct (p : Model) (q : ℝ) (a : Bool) (Y W : Wave) :=
  ∀ᶠ θ in pos0, ∀ t<0,
    let z := pt a (Real.log (-t)) θ
    Tendsto (fun w => extend Y z * softInside p q a θ t w / (eta z)^4)
      endFilter (𝓝 (extend W z))

variable (hp : Physical p P) (ha : p.α≠0) (hq : 0<q)
include hp ha hq
lemma direct (d : Admits a r Y)
    (h : ∀ x<0, Y x * Triad.centered p a x q / (x:ℂ)^4 = W x) :
    Direct p q a Y W := by
  have u := (d.lift.mul (centered hp ha hq a).lift).div_time 4
  have v := (show Lift a (r+0) W _ from
    ⟨u.grade,fun x hx => (u.real x hx).trans (h x hx)⟩).extend_eq
  unfold Direct
  rw [v]
  filter_upwards [center_limit hp ha hq a] with θ b
  exact fun t ht => ((b t ht).const_mul _).div_const _

variable (h : EOM p g pot f u)
include h
theorem direct_d (l : OpenLegs K q) (a : Bool) :
    Direct p q a (lightD p a K) (plainD p (f 0) K q a) := by
  have t : ExchangeDirect.inputs K (mag (K 0)) (mag (K 1)) (mag (K 2)) :=
    ⟨rfl,rfl,rfl,l.l,l.m,l.r⟩
  apply direct hp ha hq (((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
    (((light_f a l.l).mul (light_f a l.m)).mul (light_f a l.r)))
  intro x hx
  rw [plainD,mul_assoc _ ((p.Λ:ℂ)^3/p.α),ExchangeDirect.d_at h hp ha t a hx hq,
    ExchangeDirect.externalWeight]
  ring

variable (c : Moving R i j s) (hi : 0<mag (i q)) (hj : 0<mag (j q))
include c hi hj
theorem direct_t (a : Bool) :
    Direct p q a (lightC p a (i q) (j q)) (plainC p (f 0) i j s q a) := by
  apply direct hp ha hq (((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
    ((light_f a hi).mul (light_f a hj)))
  intro x hx
  have t : (![x] : Times 1) 0<0 := hx
  rw [plainC,physicalT_eq h c _ _ _ hq,t_eq h hp _ _ _ _ _ t hq,
    mul_assoc _ ((p.Λ:ℂ)^2/(I*p.α)),←mul_assoc ((p.Λ:ℂ)^2/(I*p.α)),ExchangeArm.line ha hi hj a hx]
  simp only [Matrix.cons_val_zero]
  ring

theorem direct_g (a : Bool) :
    Direct p q a (lightG p a (i q) (j q)) (original p (f 0) i j s a q 0) := by
  apply direct hp ha hq (((clock a (ix p.l)).scale (MWZ.sign a * coupling p)).lmul
    (across hi hj a (scalar (i q) (j q))))
  intro x hx
  rw [original_eq h hp ha c hq hx hi hj a,moving,ExchangeGradient.hard_eq,Orders.damp_zero,ExchangeGradient.poly]
  ring
end MWZ.BDOrderBC
