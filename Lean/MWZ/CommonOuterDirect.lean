module
public import MWZ.CommonOuterChange
public import MWZ.BoundaryMain
/-! The direct Wick terms of B and C. The two SK branches use
one observation surface for the soft mixing and the hard vertex. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open MWZ.BDOrderBC MWZ.ExchangeArm MWZ.ExchangeSqueezed

def sharedD (p : Model) (K : Mom) (q : ℝ) :=
  shared p (Triad.ray q) (fun a => lightD p a K) (ExchangeDirect.constantAt K)

def sharedC (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  shared p (s q) (fun a => lightC p a (i q) (j q)) (normC (i q) (j q))

variable {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave} {K : Mom}
    {R q : ℝ} {i j s : ℝ → Vec}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)

lemma regular_original {L : Bool → Wave} {W : ℝ → Wave} (r : ∀ a, Bulk.Reg (L a))
    (w : ∀ e t, W e t = damping e (-t) * (L false t + L true t)) (e : ℝ) :
    Bulk.Reg (W e) := by
  have c : Continuous (fun t => damping e (-t)) := by unfold damping;fun_prop
  exact (c.continuousOn.mul ((r false).add (r true))).congr fun t _ => w e t

lemma goodD (p : Model) (a : Bool) (K : Mom) (hq : 0<q) (he : 0<e) :
    Good p a q e (lightD p a K) (ExchangeDirect.constantAt K) := by
  have l (k : ℝ) : linearGrowth (Dyson.leg k a).f := leg_growth _ _ (Dyson.branch_sq a)
  exact good p a hq he (((ExchangeDirect.jet a _).prod (ExchangeDirect.jet a _)).prod
    (ExchangeDirect.jet a _)).value (l _) (l _) (l _)

lemma goodC (p : Model) (a : Bool) (i j : Vec) (hq : 0<q) (he : 0<e) :
    Good p a q e (lightC p a i j) (normC i j) := by
  have l (k : ℝ) : linearGrowth (Dyson.leg k a).f := leg_growth _ _ (Dyson.branch_sq a)
  have t := (ExchangeDirect.jet a (mag i)).prod (ExchangeDirect.jet a (mag j))
  unfold lightC
  simpa only [mul_one] using good p a hq he
    (U := (Dyson.leg (mag i) a).f) (V := (Dyson.leg (mag j) a).f)
    (Y := fun _ => 1) (N := normC i j) (by simpa only [mul_one,Pi.mul_apply,normC] using t.value)
    (l _) (l _) unit_growth

include h hp ha
theorem directB (l : OpenLegs K q) (hq : 0<q) :
    Change (fun e => ExchangeDirect.partialD p (f 0) (fun _ => K) e q)
      (sharedD p K q) (adjust p q (ExchangeDirect.constantAt K)) := by
  have r := Triad.radial hq
  have w (e t : ℝ) : ExchangeDirect.original p (f 0) K e q t =
      damping e (-t) * (plainD p (f 0) K q false t + plainD p (f 0) K q true t) := by
    unfold ExchangeDirect.original plainD
    ring
  have t : ExchangeDirect.inputs K (mag (K 0)) (mag (K 1)) (mag (K 2)) :=
    ⟨rfl,rfl,rfl,l.l,l.m,l.r⟩
  have eq (a : Bool) (x : ℝ) (hx : x<0) : plainD p (f 0) K q a x =
      lightD p a K x * Triad.centered p a x q / (x:ℂ)^4 := by
    rw [plainD,mul_assoc _ ((p.Λ:ℂ)^3/p.α),ExchangeDirect.d_at h hp ha t a hx hq,
      ExchangeDirect.externalWeight,lightD]
    ring
  unfold sharedD ExchangeDirect.partialD
  have j := compare (W:=fun e => ExchangeDirect.original p (f 0) K e q)
    (L:=fun a => lightD p a K) (N:=ExchangeDirect.constantAt K)
    hp ha (show 0<mag (Triad.ray q) by rwa [r])
    (fun e he a => goodD p a K (by rwa [r]) he)
    (regular_original (L:=plainD p (f 0) K q) (fun a => (directD_lift h hp ha l hq a).choose_spec.reg) w)
    (by intro e x hx;rw [w,Fintype.sum_bool,r,eq false x hx,eq true x hx];ring)
  rw [r] at j
  exact j

theorem directC_eq (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Change (fun e => partialC p (f 0) i j s e q) (sharedC p i j s q)
      (adjust p q (normC (i q) (j q))) := by
  have r := c.radial q hq
  have w (e t : ℝ) : originalC p (f 0) i j s e q t =
      damping e (-t) * (plainC p (f 0) i j s q false t + plainC p (f 0) i j s q true t) := by
    unfold originalC plainC
    ring
  have eq (a : Bool) (x : ℝ) (hx : x<0) : plainC p (f 0) i j s q a x =
      lightC p a (i q) (j q) x * Triad.centered p a x q / (x:ℂ)^4 := by
    have t : (![x] : Times 1) 0<0 := hx
    rw [plainC,physicalT_eq h c _ _ _ hq,t_eq h hp _ _ _ _ _ t hq,
      mul_assoc _ ((p.Λ:ℂ)^2/(I*p.α)),←mul_assoc ((p.Λ:ℂ)^2/(I*p.α)),ExchangeArm.line ha hi hj a hx,lightC]
    simp only [Matrix.cons_val_zero]
    ring
  have j' := compare (W:=fun e => originalC p (f 0) i j s e q)
    (L:=fun a => lightC p a (i q) (j q)) (N:=normC (i q) (j q))
    hp ha (show 0<mag (s q) by rwa [r])
    (fun e he a => goodC p a _ _ (by rwa [r]) he)
    (regular_original (L:=plainC p (f 0) i j s q) (fun a => (plainC_lift h hp ha c hq hi hj a).choose_spec.reg) w)
    (by intro e x hx;rw [w,Fintype.sum_bool,r,eq false x hx,eq true x hx];ring)
  rw [r] at j'
  exact j'

end MWZ.CommonOuter
