module
public import MWZ.CommonBCMixedBase
/-! The two hard-current insertions with two mixed lines. The unreduced
weights keep both derivative contractions of (e), and the original
current of (U), including its external normalization. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {a : Bool} {e R q : ℝ}
  {K : Mom} {g : Action.Grad} {pot f u : Wave} {i j s : ℝ → Vec}

def commonE (p : Model) (K : Mom) (a : Bool) (q e : ℝ) :=
  finiteBody p (Triad.ray q) (K 2) a (fun x => ∑ d : Bool, pairBase p K d a x) e

private def termE (p : Model) (K : Mom) (a : Bool) (n : ℕ) (x : ℝ) :=
  (-2 * (I*MWZ.sign a) * ((1-(p.c:ℂ))/(p.Λ:ℂ)^2) *
    extNorm (mag (K 0)) * extNorm (mag (K 1)) * ExchangeCarrier.polyE a K n) *
      exp (ExchangeCarrier.speed a * ↑(mag (K 0)+mag (K 1)) * x) * (x:ℂ)^n

private def kernelE (p : Model) (K : Mom) (a : Bool) (x : ℝ) :=
  termE p K a 0 x + termE p K a 1 x + termE p K a 2 x

set_option maxHeartbeats 1300000 in
private lemma pair_eq (p : Model) (ht : 0<mag (K 0)) (hu : 0<mag (K 1)) (a : Bool) :
    ∀ x : ℝ, x<0 → (∑ d : Bool, pairBase p K d a x) = kernelE p K a x * (x:ℂ)^2 := by
  intro x hx
  have z : exp (ExchangeCarrier.speed a*↑(mag (K 0)+mag (K 1))*x) =
      exp (-I*mag (K 0)*Dyson.branchSign a*x) * exp (-I*mag (K 1)*Dyson.branchSign a*x) := by
    rw [←exp_add,ExchangeCarrier.speed,ofReal_add];congr 1;ring
  simp only [kernelE,termE,z,ExchangeCarrier.polyE,Fintype.sum_bool,pairBase,ins,Window.factor,
    fac,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,Attach.slope _ ht _ hx,
    Attach.slope _ hu _ hx,Attach.light _ ht,Attach.light _ hu,Dyson.leg,Bulk.external,Bulk.light,plane]
  have k := ofReal_ne_zero.mpr hx.ne
  field_simp
  ring

theorem mixedE (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (l : BDOrderBC.OpenLegs K q) (hq : 0<q) (a : Bool) (he : 0<e) :
    Stable (commonE p K a q e) (ExchangeSurface.wickE p (f 0) K a q e) := by
  have hv (n) : Regular a (termE p K a n) :=
    ((regular_leg a (add_pos l.l l.m)).scale _).mul (regular_pow a n)
  have t : Regular a (kernelE p K a) := ((hv 0).add (hv 1)).add (hv 2)
  have y := innerAt h hp ha hq (K:=K) (l.d none) l.m l.r (l.d (some false))
  have z := SoftRetarded.path_limit.neBot
  have d : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  apply (t.mixed hp ha d l.r he (pair_eq p l.l l.m a)).congr (fun _ _ _ _ => rfl)
  intro x hx
  rw [completeBody,Triad.radial hq,ExchangeSurface.wickE,Fintype.sum_bool,Fintype.sum_bool,
    (ExchangeSurface.endpointE y _ _ hx).limUnder_eq,(ExchangeSurface.endpointE y _ _ hx).limUnder_eq]
  ring

def currentBase (p : Model) (i : Vec) (a : Bool) (x : ℝ) :=
  ((p.Λ:ℂ)^2/(I*p.α)) * (ins p .current a x * Window.external i true a x)

def commonU (p : Model) (i j s : ℝ → Vec) (a : Bool) (q e : ℝ) :=
  finiteBody p (s q) (j q) a (currentBase p (i q) a) e

private def unitU (p : Model) (k : ℝ) (a : Bool) :=
  ((p.Λ:ℂ)^2/(I*p.α)) * ((I*MWZ.sign a*Bulk.cubic (Attach.d p) p.l) *
    (-(k:ℂ)^2 * extNorm k) / p.Λ)

private lemma current_eq (p : Model) {r : Vec} (hi : 0<mag r) (a : Bool) :
    ∀ x : ℝ, x<0 → currentBase p r a x =
        unitU p (mag r) a * exp (ExchangeCarrier.speed a * mag r * x) * (x:ℂ)^2 := by
  intro x hx
  rw [currentBase,Attach.current_weight p r rfl hi a hx,unitU]
  simp only [Attach.current,vel,Dyson.leg,Bulk.external,light,plane,ExchangeCarrier.speed]
  ring

theorem mixedU (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (c : ExchangeSqueezed.Moving R i j s) (hq : 0<q)
    (hi : 0<mag (i q)) (hj : 0<mag (j q)) (a : Bool) (he : 0<e) :
    Stable (commonU p i j s a q e) (ExchangeSqueezed.surfaceU p (f 0) i j s a q e) := by
  have z := SoftRetarded.path_limit.neBot
  have d : 0<mag (s q) := by rwa [c.radial q hq]
  have t := (regular_leg a hi).scale (unitU p (mag (i q)) a)
  apply (t.mixed hp ha d hj he (current_eq p hi a)).congr (fun _ _ _ _ => rfl)
  intro x hx
  have v := ExchangeSqueezed.contract h hp ha c a hq hx hj
  rw [completeBody,c.radial q hq,currentBase,ExchangeSqueezed.surfaceU,v.2.1.limUnder_eq,
    ExchangeSqueezed.anchor]
  ring
end MWZ.CommonBC
