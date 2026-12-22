module
public import MWZ.CommonTransportAll
public import MWZ.CommonVariants
public import MWZ.CommonBCTransport
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC MWZ.Orders
variable {a : Bool} {r b t : ℝ} {W : Wave} {F G : Kernel}
set_option maxHeartbeats 1500000

open MWZ.Window MWZ.External MWZ.CommonOuter
open MWZ.CommonBC (centeredAt centered_eq miss mainTail)
variable {p : Model} {k : ℝ} {N : ℂ} {L : Bool → Wave}

open MWZ.ExchangeArm MWZ.ExchangeSqueezed
open MWZ.Attach (cycle)
open Clock.Bulk.SK
variable {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave} {K : Mom}
    {R q : ℝ} {i j s : ℝ → Vec}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)


lemma lampD (p : Model) (a : Bool) (l : OpenLegs K q) :
    ∃ r, Admits a r (lightD p a K) ∧ r<0 :=
  ⟨_,((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
      (((light_f a l.l).mul (light_f a l.m)).mul (light_f a l.r)),
      by linarith [l.l,l.m,l.r]⟩
lemma lampC (p : Model) (a : Bool) {A B : Vec} (hi : 0<mag A) (hj : 0<mag B) :
    ∃ r, Admits a r (lightC p a A B) ∧ r<0 :=
  ⟨_,((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
      ((light_f a hi).mul (light_f a hj)), by linarith⟩

include h hp ha
theorem directB (l : OpenLegs K q) (hq : 0<q) :
    Loss (fun e => ExchangeDirect.partialD p (f 0) (fun _ => K) e q)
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
  have j := all_loss (U:=fun e => ExchangeDirect.original p (f 0) K e q)
    (L:=fun a => lightD p a K) (N:=ExchangeDirect.constantAt K)
    hp ha (show 0<mag (Triad.ray q) by rwa [r])
    (fun e he a => goodD p a K (by rwa [r]) he)
    (fun a => lampD p a l)
    (regular_original (L:=plainD p (f 0) K q) (fun a => (directD_lift h hp ha l hq a).choose_spec.reg) w)
    (by intro e x hx;rw [w,Fintype.sum_bool,r,eq false x hx,eq true x hx];ring)
  rw [r] at j
  exact j

theorem directC_eq (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Loss (fun e => partialC p (f 0) i j s e q) (sharedC p i j s q)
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
  have j' := all_loss (U:=fun e => originalC p (f 0) i j s e q)
    (L:=fun a => lightC p a (i q) (j q)) (N:=normC (i q) (j q))
    hp ha (show 0<mag (s q) by rwa [r])
    (fun e he a => goodC p a _ _ (by rwa [r]) he)
    (fun a => lampC p a hi hj)
    (regular_original (L:=plainC p (f 0) i j s q) (fun a => (plainC_lift h hp ha c hq hi hj a).choose_spec.reg) w)
    (by intro e x hx;rw [w,Fintype.sum_bool,r,eq false x hx,eq true x hx];ring)
  rw [r] at j'
  exact j'


end MWZ.CommonTransport
