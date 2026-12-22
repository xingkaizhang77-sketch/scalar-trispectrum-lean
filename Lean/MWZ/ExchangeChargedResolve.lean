module
public import MWZ.ExchangeChargedWick
public import MWZ.ExchangeAbelReconstruct
/-! Consecutive integrations of the actual Wick expressions with one
soft power extracted only after the two switches have been removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {K : Mom} {q x y : ℝ}
  {g : Action.Grad} {pot f u : Wave}

def measure (p : Model) (B : ℂ) (K : Mom) (s : Option Bool) (a : Bool) (q e x b y : ℝ) :=
  damping e (-x) / (x:ℂ)^4 *
    (damping b |y| * (raw p B K q s a x y / (y:ℂ)^4))

def physical (p : Model) (X : ℝ → Mom) (s : Option Bool) (a : Bool) (q : ℝ) :=
  weight p s.isSome a (currentR (X q) s) (diagonal (X q) q s) (currentT (X q) s) (X q 1)

def Resolves (p : Model) (B : ℂ) (X : ℝ → Mom) (s : Option Bool) (a : Bool) (q : ℝ) : Prop :=
  ∀ e x : ℝ, x<0 →
    (∀ b, 0<b → IntegrableOn (measure p B (X q) s a q e x b) (Iic 0)) ∧
    Tendsto (fun b => ∫ y in Iic (0:ℝ), measure p B (X q) s a q e x b y) pos0
      (𝓝 (physical p X s a q e x * Triad.centered p a x q))

lemma resolves {X : ℝ → Mom} (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (s : Option Bool) (a : Bool) (hq : 0<q)
    (h0 : 0<mag (X q 0)) (h1 : 0<mag (X q 1)) (h2 : 0<mag (X q 2))
    (hl : 0<mag (X q 0+X q 1))
    (j : inner p s.isSome a (diagonal (X q) q s) (currentT (X q) s) (X q 1)) :
    Resolves p (f 0) X s a q := by
  intro e x hx
  let H := diagonal (X q) q s
  let Y := currentR (X q) s
  let F := source p s.isSome H (currentT (X q) s) (X q 1)
  let C := damping e (-x) / (x:ℂ)^4 * ((if s.isSome then cFactor p a else bFactor p a) *
    vel (Dyson.leg Y a).v x * Triad.centered p a x q)
  have m (b : ℝ) : measure p (f 0) (X q) s a q e x b =ᵐ[volume.restrict (Iic 0)]
      fun y => C * (damping b |y| * (vertex p H a x F y / (y:ℂ)^4)) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [measure,raw_eq_vertex h hp ha s a hx hy hq h0 h1 h2 hl]
    unfold C Y H F
    ring
  refine ⟨fun b hb => (((j x hx).1 b hb).const_mul C).congr (m b).symm,?_⟩
  have eq : physical p X s a q e x * Triad.centered p a x q = C * hard p H a F x := by
    have k := ofReal_ne_zero.mpr hx.ne
    have z : -I * Y * Dyson.branchSign a = speed a * Y := by unfold speed;ring
    change weight p s.isSome a Y H (currentT (X q) s) (X q 1) e x * _ = _
    simp only [C,weight,amplitude,F,vel,Dyson.leg,Bulk.external,light,plane,z]
    field_simp
  rw [eq]
  apply ((j x hx).2.const_mul C).congr
  intro b
  rw [integral_congr_ae (m b),integral_const_mul]
  rfl

end MWZ.ExchangeCharged
