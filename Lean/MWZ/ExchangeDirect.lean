module
public import MWZ.ExchangeDirectBase
/-! On the complete hard time axis at each nonzero soft momentum,
remove the two endpoints of the subtracted direct integrals first.
Only then extract the two soft powers. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window Clock.Bulk.SoftRetarded MWZ.External MWZ.Triad MWZ.Spectrum
variable {p : Model} {P : Bool → Wave} {v e r y z : ℝ} (hp : Physical p P)
  (ha : p.α ≠ 0) (hv : v^2=p.m^2) (b : Bool)

def Measured (p : Model) (b : Bool) (v : ℝ) (H : Wave) : Prop :=
  (∀ k : ℝ, 0<k → IntegrableOn (fun t => H t * centered p b t k) (Iio 0)) ∧
  (∀ w : ℝ, IntegrableOn (fun t => H t * Attach.wave p w t) (Iio 0)) ∧
  Tendsto (sample v (fun k => ∫ t in Iio 0, H t * centered p b t k))
    pos0 (𝓝 (∫ t in Iio 0, H t * Attach.wave p v t))

include hp ha hv
theorem full {H : Wave}
    (h : IntegrableOn (fun t => H t * Bulk.power (3/2) t) (Iio 0)) :
    Measured p b v H := by
  have a (u : ℝ) : IntegrableOn (fun t => H t * Attach.wave p u t) (Iio 0) := by
    have m : ContinuousOn (Bulk.power (ix u)) (Iio 0) :=
      fun t ht => (power_deriv _ _ ht).continuousAt.continuousWithinAt
    have z : IntegrableOn (fun t => (H t * Bulk.power (3/2) t) * Bulk.power (ix u) t) (Iio 0) := by
      apply h.norm.mono'
      · exact h.aestronglyMeasurable.mul (m.aestronglyMeasurable measurableSet_Iio)
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      rw [norm_mul _ (Bulk.power _ _),Bulk.power,Bulk.power,
        norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
      simp [ix]
    apply (z.const_mul (Triad.factor p u)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [Attach.wave,Bulk.power,Bulk.power,Bulk.power,Δ,cpow_add _ _
      (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
    ring
  have c := global_limit p.l p.m p.c (hp.growth b) (hp.asymptote b) measurableSet_Iio
    (Subset.refl _) H h
  have eq (k : ℝ) (hk : 0<k) :
      (fun t => H t * centered p b t k) =ᵐ[volume.restrict (Iio 0)]
        (fun t => tone v k * (H t * Attach.wave p v t) +
          tone (-v) k * (H t * Attach.wave p (-v) t) + H t * softError p.l p.m p.c (P b) k t) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    simp only [resolve hp ha hv b ht hk,Attach.wave]
    ring
  have j (k : ℝ) : Integrable (fun t => tone v k * (H t * Attach.wave p v t) + tone (-v) k * (H t * Attach.wave p (-v) t)) (volume.restrict (Iio 0)) := ((a v).const_mul (tone v k)).add ((a (-v)).const_mul (tone (-v) k))
  refine ⟨fun k hk => ((j k).add (c.1 k hk)).congr (eq k hk).symm,a,?_⟩
  apply Triad.identify (B := ∫ t in Iio 0, H t * Attach.wave p (-v) t)
    (by have m : 0 < p.m := Action.mu_pos p.principal;intro x;rw [x] at hv;nlinarith)
  apply c.2.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [integral_congr_ae (eq k hk),integral_add (j k) (c.1 k hk),
    integral_add ((a v).const_mul _) ((a (-v)).const_mul _),integral_const_mul,
    integral_const_mul,add_sub_cancel_left]

def three (p : Model) (b : Bool) (r y z e : ℝ) : Wave := fun t =>
  -(MWZ.sign b) * subtracted p.l e (Dyson.leg r b).f (Dyson.leg y b).f
    (Dyson.leg z b).f (extNorm r * extNorm y * extNorm z) t

def two (p : Model) (b : Bool) (r y e : ℝ) : Wave := fun t =>
  -(MWZ.sign b) * subtracted p.l e (Dyson.leg r b).f (Dyson.leg y b).f
    (fun _ => 1) (extNorm r * extNorm y) t

omit hp ha hv in
lemma jet (r : ℝ) :
    Jet (Dyson.leg r b).f (Dyson.leg r b).v (extNorm r) :=
  light_jet _ _ _ (Dyson.branch_sq b)

theorem directB (he : 0<e) :
    Measured p b v (three p b r y z e) := by
  apply full hp ha hv b
  have l (k : ℝ) : linearGrowth (Dyson.leg k b).f := leg_growth _ _ (Dyson.branch_sq b)
  have q := ((jet b r).prod (jet b y)).prod (jet b z)
  have a := (envelope p.l (U := (Dyson.leg r b).f) (V := (Dyson.leg y b).f)
    (T := (Dyson.leg z b).f) q.value he (l r) (l y) (l z)).const_mul (-(MWZ.sign b))
  simpa only [IntegrableOn,three,mul_assoc] using a

theorem directC (he : 0<e) :
    Measured p b v (two p b r y e) := by
  apply full hp ha hv b
  have l (k : ℝ) : linearGrowth (Dyson.leg k b).f := leg_growth _ _ (Dyson.branch_sq b)
  have q := (jet b r).prod (jet b y)
  have a := (envelope p.l (U := (Dyson.leg r b).f) (V := (Dyson.leg y b).f)
    (T := fun _ => 1) (N := extNorm r * extNorm y)
    (by simpa only [mul_one,Pi.mul_apply] using q.value) he (l r) (l y) unit_growth).const_mul (-(MWZ.sign b))
  simpa only [IntegrableOn,two,mul_assoc] using a
end MWZ.ExchangeDirect
