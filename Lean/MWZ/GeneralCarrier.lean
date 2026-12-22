module
public import MWZ.GeneralCarrierFar
public import MWZ.ExchangeSqueezedPathMix

/-! The hard mixed integral at unequal lengths, with the physical
switch removed first, agrees at leading order with its limiting value. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate MWZ.ExchangeCarrier
open MWZ.ExchangeSqueezed (normU)
open Clock.Bulk.SoftRetarded (dilation)

variable {M H : Weight} {v : ℝ} {N : Wave} {r y : ℝ → ℝ}
variable {p : Model} {P : Bool → Wave} {R : ℝ} {c : ℂ}

def Complete (v : ℝ) (M : Weight) (J : ℝ → Wave) : Prop :=
  (∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
    IntegrableOn (fun t => M q e t * Bulk.power (Δ v) t) (Iio 0) ∧
    IntegrableOn (fun t => J e t * Bulk.power (Δ v) t) (Iio 0)) ∧
  Reads (fun q e => (∫ t in Iio (0:ℝ), M q e t * Bulk.power (Δ v) t) -
    (∫ t in Iio (0:ℝ), J e t * Bulk.power (Δ v) t)) 0

lemma close {S : ℂ} (f : Far M (fun _ => Bulk.power (Δ v)) S) (w : FinalTime M) :
    (∀ q e : ℝ, 0<q → 0<e → IntegrableOn (fun t => M q e t * Bulk.power (Δ v) t) (Iio 0)) ∧
    Reads (fun q e => ∫ t in Iio (0:ℝ), M q e t * Bulk.power (Δ v) t)
      (S + interval (M 0 0) (Bulk.power (Δ v))) := by
  have i (q e : ℝ) (hq : 0<q) (he : 0<e) :
      IntegrableOn (fun t => M q e t * Bulk.power (Δ v) t) (Iio 0) := by
    obtain ⟨C,b⟩ := w.envelope q e he.le
    obtain ⟨A,a,j⟩ := (test v).control
    have l : IntegrableOn (fun t => M q e t * Bulk.power (Δ v) t) late := by
      refine ((area.const_mul C).const_mul A).mono' ?_ (control b a j)
      exact (((w.regular q e).mul (test v).reg).mono Ioo_subset_Iio_self).aestronglyMeasurable
        measurableSet_Ioo
    refine ((f.1 q e hq he).union l).mono_set ?_
    intro t ht
    exact (le_or_gt t (-1)).imp id (fun u => ⟨u,ht⟩)
  have b : Reads (fun q e => interval (M q e) (Bulk.power (Δ v)))
      (interval (M 0 0) (Bulk.power (Δ v))) :=
    ⟨fun q => interval (M q 0) (Bulk.power (Δ v)),
      .of_forall fun q => vary (w.fixed q) (test v),vary w.moving (test v)⟩
  refine ⟨i,(f.2.add b).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  filter_upwards [self_mem_nhdsWithin] with e he using glue (i q e hq he)

lemma complete (f : Both v M) (w : FinalTime M) : Complete v M (M 0) := by
  obtain ⟨S,a,b⟩ := f
  have c : Tests (fun _ => M 0 0) (M 0 0) := by
    obtain ⟨_,d⟩ := w.envelope 0 0 le_rfl
    exact ⟨⟨_,.of_forall fun _ => d⟩,fun _ _ => tendsto_const_nhds,fun _ => w.regular 0 0⟩
  have r := close a w
  have l := close b ⟨fun _ => w.regular 0,fun _ => w.envelope 0,fun _ => w.fixed 0,c⟩
  refine ⟨?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact fun e he => ⟨r.1 q e hq he,l.1 q e hq he⟩
  simpa only [origin,sub_self] using r.2.sub l.2

lemma Complete.congr {J : ℝ → Wave} (h : Complete v M J)
    (k : ∀ᶠ q in pos0, M q = H q) : Complete v H J := by
  refine ⟨(k.and h.1).mono fun _ m => m.1 ▸ m.2,h.2.congr ?_⟩
  filter_upwards [k] with q hq
  rw [hq]
  exact .of_forall fun _ => rfl

open scoped Classical

theorem actual (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool)
    (hr : 0<R) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 R))
    (dn : Tendsto N pos0 (𝓝 c)) (v : ℝ) :
    Complete v (fun q => leg P a (r q) (y q) (N q)) (leg P a R R c) := by
  let B := R + ‖c‖ + 1
  have g : R < B := by unfold B; linarith [norm_nonneg c]
  have j : ‖c‖ < B := by unfold B; linarith
  let s := {q : ℝ | y q ∈ Icc (R/2) B ∧ ‖N q‖≤B}
  have hs : s ∈ pos0 :=
    (dy.eventually (Icc_mem_nhds (half_lt_self hr) g)).and (dn.norm.eventually (ge_mem_nhds j))
  have u : Scales (safe s y R) (safe s N c) := by
    refine ⟨⟨safe_limit hs dy,safe_limit hs dn⟩,R/2,B,half_pos hr,?_⟩
    intro q
    unfold safe
    split
    · rename_i l
      exact ⟨l.1.1.1,l.1.1.2,l.1.2⟩
    exact ⟨(half_lt_self hr).le,g.le,j.le⟩
  have b := complete (moving hp ha a u (safe_limit hs dr) (by rwa [safe_zero]) v)
    (leg_final u (safe_limit hs dr) hp a)
  simp only [safe_zero] at b
  apply b.congr
  filter_upwards [hs,self_mem_nhdsWithin] with q l m
  simp [safe,l,(mem_Ioi.mp m).ne']

theorem coeff (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool)
    (hR : 0<R) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 R))
    (dn : Tendsto N pos0 (𝓝 c)) (v : ℝ) :
    Reads (fun q e => (∫ t in Iio (0:ℝ), leg P a (r q) (y q) (N q) e t * Bulk.power (Δ v) t) -
      (∫ t in Iio (0:ℝ), leg P a R R c e t * Bulk.power (Δ v) t)) 0 :=
  (actual hp ha a hR dr dy dn v).2

theorem integrable (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool)
    (hR : 0<R) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 R))
    (dn : Tendsto N pos0 (𝓝 c)) (v : ℝ) :
    ∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
      IntegrableOn (fun t => leg P a (r q) (y q) (N q) e t * Bulk.power (Δ v) t) (Iio 0) ∧
      IntegrableOn (fun t => leg P a R R c e t * Bulk.power (Δ v) t) (Iio 0) :=
  (actual hp ha a hR dr dy dn v).1

theorem normU_limit (p : Model) (a : Bool)
    (hR : 0<R) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 R)) :
    Tendsto (fun q => normU p a (r q) (y q)) pos0 (𝓝 (normU p a R R)) := by
  have t : Tendsto (fun q => (r q:ℂ)) pos0 (𝓝 (R:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp dr
  have j : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (R:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp dy
  have m : Tendsto (fun q => dilation (y q) p.l) pos0 (𝓝 (dilation R p.l)) :=
    ((hasDerivAt_id' (R:ℂ)).cpow_const (c := -3+ix p.l) (ofReal_mem_slitPlane.mpr hR)).continuousAt.tendsto.comp j
  have h : Tendsto (fun q => extNorm (r q)) pos0 (𝓝 (extNorm R)) :=
    tendsto_const_nhds.div ((t.pow 3).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')))
  exact (((t.pow 2).const_mul _).mul h).mul (continuous_star.continuousAt.tendsto.comp m)

end MWZ.GeneralCarrier
