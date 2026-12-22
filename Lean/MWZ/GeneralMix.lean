module
public import MWZ.GeneralDirect
public import MWZ.GeneralCarrier
/-! Exact placement of a hard mixing. Keep its own momentum when
integrating the inner line. Compare only the other external derivative. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum
open MWZ.ExchangeSqueezed (normU)
open Clock.Bulk.SoftRetarded (rescale endFilter path_limit)

def mix (w : Cutoffs) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) :=
  pairMoment w p i j q true a v + pairMoment w p i j q false a v

def piece (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) (w : Cutoffs) (x : ℝ) :=
  outside p i a v x * lineAt w p j q a x

variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
  (q a : Bool) (v : ℝ)

include hj in
lemma inner_sum (b : Bool) {x : ℝ} (hx : x∈Icc w.a w.b) :
    rawIntegral w p j q a b x = inner w p j q false a b x + inner w p j q true a b x := by
  have integ (y : Bool) : Integrable (fun t => ins p (.mixing q y) b t *
      Window.external j y b t * prop p j ![a,b] ![x,t] 0 1) (window w) := by
    have g := ((insertion_reg (w:=w) p ![a,b] 1 (.mixing q y)).mul
      (light_reg ![a,b] 1 y j)).mul (hard_reg p ![a,b] 0 1 hj)
    have c : ContinuousOn (fun t : ℝ => (![x,t] : Times 2)) (Icc w.a w.b) := by
      apply continuousOn_pi.mpr
      intro z
      fin_cases z
      · exact continuousOn_const
      · exact continuousOn_id
    have b' := g.comp c (by intro t ht z _;fin_cases z;exact hx;exact ht)
    have l := b'.integrableOn_compact (μ:=window w) isCompact_Icc
    unfold IntegrableOn at l
    rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ t ∂window w, t∈Icc w.a w.b from
      (Dyson.conformal w).support)] at l
    exact l
  simp only [rawIntegral,rawVertex,add_mul,Split.inner]
  exact integral_add (integ false) (integ true)

include hj in
theorem mixed_density (i : Vec) :
    mix w p i j q a v = ∫ x, piece p i j q a v w x ∂window w := by
  have g (y b : Bool) := outer_int w p hj i q y a b v
  simp only [mix,pairMoment,nested w p hj]
  have h (y : Bool) : Integrable (fun x => outside p i a v x * inner w p j q y a true x +
      outside p i a v x * inner w p j q y a false x) (window w) := (g y true).add (g y false)
  rw [← integral_add (g true true) (g true false),
      ← integral_add (g false true) (g false false), ← integral_add (h true) (h false)]
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal w).support] with x hx
  simp only [piece,lineAt,inner_sum w p hj q a _ hx]
  ring

lemma swap_mix (j : Vec) : mix w p j (-j) q a v = mix w p (-j) j q a v := by
  have e (z : Bool) : Split.mixed p j (-j) q z = Split.mixed p (-j) j q z := by
    funext a t
    simp only [Split.mixed,prop,Window.external,mag_flip]
  simp only [mix,pairMoment,e]

def changeMix (w : Cutoffs) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) :=
  mix w p i j q a v - mix w p (-j) j q a v

theorem decompose (i j : Vec) :
    rawAt w p i j q a v =
      (rawAt w p (-j) j q a v + rawAt w p (-i) i q a v)/2 +
      (triplet w p i j q a v - (triplet w p (-j) j q a v + triplet w p (-i) i q a v)/2) +
      changeMix w p i j q a v + changeMix w p j i q a v ∧
    (∀ k l : Vec, 0<mag l → mix w p k l q a v =
      ∫ t, piece p k l q a v w t ∂window w) ∧
    triplet w p i j q a v = ∫ t, directFn p i j q a v t ∂window w := by
  refine ⟨?_,fun k _ h => mixed_density w p h q a v k,triplet_density p q a v w i j⟩
  have b (k l : Vec) : rawAt w p k l q a v =
      triplet w p k l q a v + (mix w p k l q a v + mix w p l k q a v) := rfl
  simp only [b,changeMix,swap_mix]
  ring

def innerDone (p : Model) (i j : Vec) (q a : Bool) (v e t : ℝ) :=
  InIn.damping e (-t) * (-1/(t:ℂ))^4 * limUnder endFilter (fun w => piece p i j q a v w t)

def mixedIntegral (p : Model) (i j : Vec) (q a : Bool) (v e : ℝ) :=
  ∫ t in Iio (0:ℝ), innerDone p i j q a v e t

def mixDifference (p : Model) (i j : Vec) (q a : Bool) (v e : ℝ) :=
  mixedIntegral p i j q a v e - mixedIntegral p (-j) j q a v e

variable {p} {P : Bool → Wave} (hp : Physical p P)

include hp hj in
theorem has_inner (i : Vec) {t : ℝ} (ht : t<0) :
    Tendsto (fun w => piece p i j q a v w t) endFilter
      (𝓝 (limUnder endFilter (fun w => piece p i j q a v w t))) := by
  have := path_limit.neBot
  have g : ∃ z, Tendsto (fun w => lineAt w p j q a t) endFilter (𝓝 z) := by
    cases q
    · exact ⟨_,hp.actual j hj a t ht⟩
    · exact ⟨_,(ExchangeBox.line_limit hp hj a ht).1⟩
  obtain ⟨z,h⟩ := g
  have u := h.const_mul (outside p i a v t)
  unfold piece
  rw [u.limUnder_eq]
  exact u

def carrier (P : Bool → Wave) (p : Model) (a : Bool) (r y v e t : ℝ) :=
  ExchangeCarrier.leg P a r y (normU p a r y) e t * Bulk.power (Δ v) t

def unit (p : Model) := I*p.α / (p.Λ:ℂ)^2

include hp hi hj in
lemma inner_eval (e : ℝ) {t : ℝ} (ht : t<0) :
    innerDone p i j true a v e t =
      unit p * carrier P p a (mag i) (mag j) v e t := by
  have := path_limit.neBot
  have l := ((ExchangeBox.line_limit hp hj a ht).1).const_mul (outside p i a v t)
  simp only [innerDone,piece]
  rw [l.limUnder_eq,(ExchangeBox.line_limit hp hj a ht).2,outside,Attach.current_weight p _ rfl hi a ht]
  have k := ofReal_ne_zero.mpr ht.ne
  simp only [carrier,ExchangeCarrier.leg,normU,Attach.current,vel,Dyson.leg,Bulk.external,
    light,plane,rescale,pref,map_mul,map_div₀,conj_ofReal,unit]
  field_simp [ofReal_ne_zero.mpr p.scale_pos.ne']

include hp hj in
lemma inner_conj (i : Vec) (e : ℝ) {t : ℝ} (ht : t<0) :
    innerDone p i j false a v e t = conj (innerDone p i j true (!a) (-v) e t) := by
  have := path_limit.neBot
  have l := continuous_star.continuousAt.tendsto.comp (has_inner hj true (!a) (-v) hp i ht)
  have c : conj (Bulk.power (Δ (-v)) t) = Bulk.power (Δ v) t := by
    have b : Δ v = conj (Δ (-v)) := by simp [Δ,ix,map_ofNat]
    rw [Bulk.power,Bulk.power,b,cpow_conj _ _
      (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le)];exact Real.pi_ne_zero.symm),conj_ofReal]
  have h : limUnder endFilter (fun w => piece p i j false a v w t) =
      conj (limUnder endFilter (fun w => piece p i j true (!a) (-v) w t)) := by
    apply Tendsto.limUnder_eq
    apply l.congr
    intro w
    change conj (piece p i j true (!a) (-v) w t) = _
    simp only [piece,outside,map_mul,current_flip,
      ext_flip,line_flip,c,Bool.not_not,Bool.not_true]
  rw [innerDone,innerDone,h,map_mul]
  simp [InIn.damping,← exp_conj]
end MWZ.General
