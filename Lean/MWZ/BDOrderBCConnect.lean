module
public import MWZ.BDOrderBCLayer
/-! Identify the continuation of each charged outer kernel by
the actual inner SK convolution, at the moving contour time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded MWZ.ExchangeCharged MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {S : Bool → Hol} {W : Wave}
  {V : Bool → Wave} {A : ℂ} {k q t : ℝ} {i j : Vec} {K : Mom}

def subtractLine (p : Model) (q : ℝ) (z v : ℂ) :=
  ((softScale p q)⁻¹ / pref p) *
  (v - pref p * SoftRetarded.weight (-p.l) p.m I (extNorm q) * exp (ix (-p.l)*z))

def softInside (p : Model) (q : ℝ) (a : Bool) (θ x : ℝ) (w : Cutoffs) :=
  subtractLine p q (pt a (Real.log (-x)) θ)
    (pref p * insert p q a (soft p q) θ x w)

lemma subtract_cont (p : Model) (q : ℝ) (z : ℂ) :
    Continuous (subtractLine p q z) := by unfold subtractLine;fun_prop

def connected (p : Model) (K : Mom) (o : Option Bool) (a : Bool) (z v u : ℂ) :=
  amplitude p o.isSome a (currentR K o) *
    (planeWave a (currentR K o) z * v)/(eta z)^2 * u

def insertCurrent (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (θ x : ℝ) (w : Cutoffs) :=
  let h := ExchangeCharged.diagonal K q o
  let V := ExchangeCharged.source p o.isSome h (currentT K o) (K 1)
  connected p K o a (pt a (Real.log (-x)) θ)
    (insert p h a (fun b => extend (V b)) θ x w) (softInside p q a θ x w)

variable (hp : Physical p P) (ha : p.α≠0)
include hp ha

lemma center_formula (hq : 0<q) (a : Bool) :
    extend (fun t => Triad.centered p a t q) =
      fun z => subtractLine p q z (extend (removed p P a q) z) := by
  have d := (soft_jet hp ha hq a).lift
  have j := ((timePower a (ix (-p.l))).scale
    (pref p * SoftRetarded.weight (-p.l) p.m I (extNorm q)))
  have b := (d.grade.sub j).scale ((softScale p q)⁻¹ / pref p)
  apply Lift.extend_eq (a:=a) (r:=0)
  refine ⟨b,fun t ht => ?_⟩
  rw [subtractLine,d.real _ ht,Triad.centered_eq hp a ht hq,measured,External.particular,localTerm]
  rw [Bulk.power,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),LogPlane.edge,
    ← ofReal_log (neg_pos.mpr ht).le]
  ring_nf

lemma center_limit (hq : 0<q) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ t<0, Tendsto (softInside p q a θ t)
      endFilter (𝓝 (extend (fun x => Triad.centered p a x q) (pt a (Real.log (-t)) θ))) := by
  rw [center_formula hp ha hq a]
  filter_upwards [(soft_line hp ha hq a).ray] with θ h
  intro t ht
  exact (subtract_cont p q _).continuousAt.tendsto.comp (h t ht)

lemma current_formula (hq : 0<q) (l : OpenLegs K q) (o : Option Bool) (a : Bool) :
    let h := ExchangeCharged.diagonal K q o
    let V := ExchangeCharged.source p o.isSome h (currentT K o) (K 1)
    extend (Orders.B.kernel p K q o a 0) =
      fun z => connected p K o a z (extend (hard p h a V) z)
        (extend (fun x => Triad.centered p a x q) z) := by
  have b := (charged_line hp ha o.isSome a (l.d o) (l.tpos o) l.m (l.ineq o)).jet.lift
  have j := (centered hp ha hq a).lift
  have x := (((((plane_bound (l.rpos o) a).mul b.grade).scale
    (amplitude p o.isSome a (currentR K o))).div_time 2).mul j.grade)
  dsimp only
  apply Lift.extend_eq (a:=a) (r:= -currentR K o + max 0 (ExchangeCharged.diagonal K q o + -currentT K o)+0)
  refine ⟨x,fun t ht => ?_⟩
  rw [connected,b.real t ht,j.real t ht,planeWave,edge_eta ht,
    Orders.B.kernel,ExchangeCharged.physical,ExchangeCharged.weight,Orders.damp_zero,one_mul,ExchangeCarrier.speed,
    show -I * ↑(currentR K o) * Dyson.branchSign a = -I * Dyson.branchSign a * ↑(currentR K o) by ring]

theorem current_limit (hq : 0<q) (l : OpenLegs K q) (o : Option Bool) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ t<0, Tendsto (insertCurrent p K q o a θ t) endFilter
      (𝓝 (extend (Orders.B.kernel p K q o a 0) (pt a (Real.log (-t)) θ))) := by
  have v := current_formula hp ha hq l o a
  dsimp only at v
  rw [v]
  filter_upwards [(charged_line hp ha o.isSome a (l.d o) (l.tpos o) l.m (l.ineq o)).ray,
    center_limit hp ha hq a] with θ h j
  intro t ht
  have u := h t ht
  simp only [one_mul] at u
  exact (((u.const_mul _).const_mul _).div_const _).mul (j t ht)

end MWZ.BDOrderBC
