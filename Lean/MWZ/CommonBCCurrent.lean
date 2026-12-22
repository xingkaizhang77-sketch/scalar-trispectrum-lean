module
public import MWZ.CommonBCGraph
/-! The common-surface charged current is the iterated integral of
the finite upper-cutoff diagrams, with its own inner Abel switch. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray)
open MWZ.ExchangeCarrier (speed)
variable {q y e : ℝ} {K : Mom} {o : Option Bool}

def densityAt (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (e b x d y : ℝ) :=
  damping e (-x) / (x:ℂ)^4 * (damping d |y| * (rawAt p K q o a b x y / (y:ℂ)^4))

def commonCurrent (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (e b x : ℝ) :=
  limUnder pos0 (fun d => ∫ y in Iic b, densityAt p K q o a e b x d y)

def visible (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (e b x : ℝ) :=
  let r := currentR K o
  let h := ExchangeCharged.diagonal K q o
  let U := sourceAt p o.isSome h (currentT K o) (K 1) b
  outer (fun t => amplitude p o.isSome a r * exp (speed a*r*t) * limited p h a b U t) e x *
    centeredAt p (ray q) a b x

structure Reached (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Prop where
  partInt : ∀ e b x, x≤b → b<0 → ∀ d, 0<d →
    IntegrableOn (densityAt p K q o a e b x d) (Iic b)
  reading : ∀ e b x, x≤b → b<0 →
    Tendsto (fun d => ∫ y in Iic b, densityAt p K q o a e b x d y)
      pos0 (𝓝 (visible p K q o a e b x))
  stable : ∀ e : ℝ, 0<e → Stable (commonCurrent p K q o a e) (Orders.B.kernel p K q o a e)

lemma Reached.enter (m : Reached p K q o a) (hx : x≤b) (hb : b<0) :
    Orders.Twice pos0 atBot (fun d T => ∫ y in T..b, densityAt p K q o a e b x d y)
      (commonCurrent p K q o a e b x) := by
  rw [commonCurrent,(m.reading e b x hx hb).limUnder_eq]
  refine ⟨_,m.reading e b x hx hb,?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact intervalIntegral_tendsto_integral_Iic _ (m.partInt _ _ _ hx hb d hd) tendsto_id

variable (hp : Physical p P) (ha : p.α≠0) (l : BDOrderBC.OpenLegs K q)
  (m : Prepared p (ExchangeCharged.diagonal K q o) (currentT K o) (K 1) a)
include hp ha l m

lemma read_at (e : ℝ) (hx : x≤b) (hb : b<0) :
    (∀ d, 0<d → IntegrableOn (densityAt p K q o a e b x d) (Iic b)) ∧
    Tendsto (fun d => ∫ y in Iic b, densityAt p K q o a e b x d y)
      pos0 (𝓝 (visible p K q o a e b x)) := by
  let H := ExchangeCharged.diagonal K q o
  let Y := currentR K o
  let F := sourceAt p o.isSome H (currentT K o) (K 1) b
  let C := damping e (-x) / (x:ℂ)^4 * ((if o.isSome then cFactor p a else bFactor p a) *
    vel (Dyson.leg Y a).v x * centeredAt p (ray q) a b x)
  have hx' := lt_of_le_of_lt hx hb
  have j := m.certified hp l.m o.isSome hx hb
  have eq (d : ℝ) : densityAt p K q o a e b x d =ᵐ[volume.restrict (Iic b)]
      fun y => C * part p H a x F d y := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [densityAt,raw_at ha l o a b hx' (lt_of_le_of_lt (mem_Iic.mp hy) hb)]
    unfold C H F Y part
    ring
  refine ⟨fun d hd => ((j.int d hd).const_mul C).congr (eq d).symm,?_⟩
  have z : visible p K q o a e b x = C * limited p H a b F x := by
    have n := ofReal_ne_zero.mpr hx'.ne
    have g : -I*Y*Dyson.branchSign a = speed a * Y := by unfold speed;ring
    change outer (fun t : ℝ => amplitude p o.isSome a Y * exp (speed a * Y * t) *
      limited p H a b F t) e x * _ = _
    simp only [C,outer,ExchangeCharged.amplitude,vel,Dyson.leg,Bulk.external,light,plane,g]
    field_simp
  rw [z]
  apply (j.limit.const_mul C).congr
  intro d
  rw [integral_congr_ae (eq d),integral_const_mul]
  rfl

theorem reached (hq : 0<q) : Reached p K q o a := by
  refine ⟨fun e _ _ hx hb => (read_at hp ha l m e hx hb).1,
    fun e _ _ hx hb => (read_at hp ha l m e hx hb).2,fun e he => ?_⟩
  have w := (regular_leg a (l.rpos o)).scale (amplitude p o.isSome a (currentR K o))
  have d : 0<mag (ray q) := by rwa [Triad.radial hq]
  apply (m.stable o.isSome (l.d o) w hp ha l.m d he).congr
  · intro b hb x hx
    rw [commonCurrent,(read_at hp ha l m e hx hb).2.limUnder_eq]
    rfl
  intro x _
  rw [Triad.radial hq]
  simp only [outer,Orders.B.kernel,ExchangeCharged.physical,ExchangeCharged.weight,mul_assoc]

end MWZ.CommonBC
