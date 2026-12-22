module
public import MWZ.ExchangeArmDirect
public import MWZ.ExchangeDirectFP
public import MWZ.ExchangeSqueezedPathEnds
/-! Physical three-leg paths. Remove the two time cutoffs of the charged
non-derivative Wick sum before measuring the harmonic. The regulator
on the past half-axis is kept strictly positive throughout this lemma. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach MWZ.ExchangeDirect
open MWZ.ExchangeSqueezed
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R q x e v : ℝ} (h : EOM p g pot f u) (hp : Physical p P)
  (ha : p.α ≠ 0) (hR : 0<R) (c : Moving R i j s) (hv : v^2=p.m^2) (he : 0<e)

def originalC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e q x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^2/(I*p.α)) *
    (physicalT p B i j s none false ![x] q + physicalT p B i j s none true ![x] q)

def partialC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e q : ℝ) :=
  subtract p (originalC p B i j s e q) (normC (i q) (j q)) q

def readC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e q : ℝ) :=
  limUnder Tilt.ends (partialC p B i j s e q)

def sectionC (p : Model) (r y : ℝ) (a : Bool) (e q : ℝ) :=
  ∫ t in Iio (0:ℝ), moment p r y a e q t

def projected (p : Model) (R v e : ℝ) (a : Bool) :=
  ∫ t in Iio (0:ℝ), two p a R R e t * Attach.wave p v t

def branchC (p : Model) (i j : ℝ → Vec) (e q : ℝ) :=
  sectionC p (mag (i q)) (mag (j q)) false e q +
  sectionC p (mag (i q)) (mag (j q)) true e q

include h hp ha hR c in
theorem crossed :
    ∀ᶠ q in pos0, ∀ e : ℝ, 0<e → Tendsto (partialC p (f 0) i j s e q) Tilt.ends
      (𝓝 (branchC p i j e q - normC (i q) (j q) * ExchangeReference.readout p q)) := by
  filter_upwards [c.scale.eventually (lt_mem_nhds hR),c.swap.scale.eventually (lt_mem_nhds hR),
      self_mem_nhdsWithin] with q hi hj hq
  intro e he
  have d (a : Bool) : IntegrableOn (moment p (mag (i q)) (mag (j q)) a e q) (Iio 0) :=
    (directC hp ha rfl a he).1 q hq
  have m : (fun t => originalC p (f 0) i j s e q t + normC (i q) (j q) * ExchangeReference.ref p q t)
      =ᵐ[volume.restrict (Iio 0)] fun t => moment p (mag (i q)) (mag (j q)) false e q t +
        moment p (mag (i q)) (mag (j q)) true e q t := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [originalC,physicalT_eq h c _ _ _ hq,physicalT_eq h c _ _ _ hq]
    exact raw_eq h hp ha hi hj ht hq
  have w := release (W := originalC p (f 0) i j s e q) (L := normC (i q) (j q))
    hp ha hq (((d false).add (d true)).congr m.symm)
  rw [integral_congr_ae m,integral_add (d false) (d true)] at w
  exact w

include h hp ha hR c he in
theorem lateC :
    ∀ᶠ q in pos0, Tendsto (partialC p (f 0) i j s e q) Tilt.ends
      (𝓝 (branchC p i j e q - normC (i q) (j q) * ExchangeReference.readout p q)) := by
  exact (crossed h hp ha hR c).mono fun _ H => H e he

include h hp ha hR c hv he in
theorem fullC :
    (∀ᶠ q in pos0, Tendsto (partialC p (f 0) i j s e q) Tilt.ends
      (𝓝 (readC p (f 0) i j s e q))) ∧
    Tendsto (Triad.sample v (readC p (f 0) i j s e)) pos0
      (𝓝 (projected p R v e false + projected p R v e true)) := by
  have w := lateC h hp ha hR c he
  have eq := w.mono (fun _ z => z.limUnder_eq)
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  have a (b : Bool) : Tendsto (Triad.sample v (fun q =>
      sectionC p (mag (i q)) (mag (j q)) b e q)) pos0 (𝓝 (projected p R v e b)) := by
    have t := (sample_zero n (moving_err hp ha hR c.scale c.swap.scale he b)).add
      (directC (r := R) (y := R) hp ha hv b he).2.2
    rw [zero_add] at t
    exact t.congr fun _ => by simp only [Triad.sample,moment,sectionC]; ring
  have b : Tendsto (Triad.sample v (branchC p i j e)) pos0
      (𝓝 (projected p R v e false + projected p R v e true)) :=
    ((a false).add (a true)).congr fun _ => by simp only [Triad.sample,branchC]; ring
  refine ⟨w.mono (fun _ z => by rw [readC,z.limUnder_eq]; exact z),?_⟩
  apply (restore hp ha n (bounds hR c.scale c.swap.scale).1 b).congr'
  filter_upwards [eq,(Spectrum.shrink (show 0<dilation v from Real.exp_pos _)).eventually eq]
    with q q₁ q₂
  rw [Triad.sample,Triad.sample,readC,readC,q₁,q₂]
  rfl

def MovingDirect (p : Model) (B : ℂ) : Prop :=
  ∀ (R : ℝ) (i j s : ℝ → Vec), 0<R → Moving R i j s →
    ∀ v e : ℝ, v^2=p.m^2 → 0<e →
    (∀ᶠ q in pos0, Tendsto (partialC p B i j s e q) Tilt.ends
      (𝓝 (readC p B i j s e q))) ∧
    Tendsto (Triad.sample v (readC p B i j s e)) pos0
      (𝓝 (projected p R v e false + projected p R v e true))

include h hp ha in
theorem moving_direct : MovingDirect p (f 0) :=
  fun _ _ _ _ hR c _ _ hv he => fullC h hp ha hR c hv he

end MWZ.ExchangeArm
