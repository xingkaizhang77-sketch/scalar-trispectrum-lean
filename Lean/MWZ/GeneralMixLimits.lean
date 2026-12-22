module
public import MWZ.GeneralMix
/-! No common hard direction and no lower bound on a mixing coefficient
are needed. Take the boundary value for each placement and SK label. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.ExchangeSqueezed (normU)
open Clock.Bulk.SoftRetarded (endFilter)
variable {p : Model} {P : Bool → Wave} (hp : Physical p P) (ha : p.α≠0)
  {R : ℝ} {i j : ℝ → Vec}
  (hR : 0<R) (hi : Tendsto (fun u => mag (i u)) pos0 (𝓝 R))
  (hj : Tendsto (fun u => mag (j u)) pos0 (𝓝 R)) (q a : Bool) (v : ℝ)

def integrals (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Prop :=
  (∀ t, t<0 → Tendsto (fun w => piece p i j q a v w t) endFilter
    (𝓝 (limUnder endFilter (fun w => piece p i j q a v w t)))) ∧
  ∀ e, 0<e → IntegrableOn (innerDone p i j q a v e) (Iio 0)

def comparedMix (p : Model) (i j : ℝ → Vec) (q a : Bool) (v : ℝ) : Prop :=
  (∀ᶠ u in pos0, integrals p (i u) (j u) q a v ∧ integrals p (-(j u)) (j u) q a v) ∧
  Reads (fun u e => mixDifference p (i u) (j u) q a v e) 0

include hp ha hR hi hj in
lemma positive : comparedMix p i j true a v := by
  have c := GeneralCarrier.normU_limit p a hR hi hj
  have d := GeneralCarrier.normU_limit p a hR hj hj
  have u := GeneralCarrier.coeff hp ha a hR hi hj c v
  have y := GeneralCarrier.coeff hp ha a hR hj hj d v
  have b := GeneralCarrier.integrable hp ha a hR hi hj c v
  have g := GeneralCarrier.integrable hp ha a hR hj hj d v
  constructor
  · filter_upwards [b,g,hi.eventually (lt_mem_nhds hR),hj.eventually (lt_mem_nhds hR)]
      with t z w l r
    refine ⟨⟨fun _ ht => has_inner r true a v hp _ ht, fun e he => ?_⟩,
      ⟨fun _ ht => has_inner r true a v hp _ ht, fun e he => ?_⟩⟩
    · apply ((z e he).1.const_mul (unit p)).congr
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      exact (inner_eval l r a v hp e hx).symm
    · apply ((w e he).1.const_mul (unit p)).congr
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have j' := inner_eval (i:=-(j t)) (by rwa [mag_flip]) r a v hp e hx
      rw [mag_flip] at j'
      exact j'.symm
  have f := (const (unit p)).mul (u.sub y)
  rw [sub_zero,mul_zero] at f
  apply f.congr
  filter_upwards [hi.eventually (lt_mem_nhds hR),hj.eventually (lt_mem_nhds hR)] with t l r
  filter_upwards with e
  have z {k : Vec} (h : 0<mag k) :
      mixedIntegral p k (j t) true a v e =
        unit p * ∫ x in Iio (0:ℝ), carrier P p a (mag k) (mag (j t)) v e x := by
    rw [mixedIntegral,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact inner_eval h r a v hp e hx
  rw [mixDifference,z l,z (show 0<mag (-(j t)) by rwa [mag_flip]),mag_flip,
    sub_sub_sub_cancel_right,mul_sub]
  rfl

include hp in
lemma integral_flip {u w : Vec} (hw : 0<mag w) (e : ℝ) :
    mixedIntegral p u w false a v e = conj (mixedIntegral p u w true (!a) (-v) e) := by
  rw [mixedIntegral,mixedIntegral,← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  exact inner_conj hw a v hp _ e ht

include hp ha hR hi hj in
theorem compare_both : comparedMix p i j q a v := by
  cases q
  · obtain ⟨d,L,h,k⟩ := positive hp ha hR hi hj (!a) (-v)
    have r := hj.eventually (lt_mem_nhds hR)
    constructor
    · filter_upwards [r,d] with u hu l
      have j' {y : Vec} (m : integrals p y (j u) true (!a) (-v)) :
          integrals p y (j u) false a v := by
        refine ⟨fun _ ht => has_inner hu false a v hp _ ht,fun e he => ?_⟩
        have g : Integrable (fun x => conj (innerDone p y (j u) true (!a) (-v) e x))
            (volume.restrict (Iio (0:ℝ))) := by
          have u' := m.2 e he
          exact Integrable.mono u' (continuous_star.comp_aestronglyMeasurable u'.1)
            (.of_forall fun _ => (norm_conj _).le)
        apply g.congr
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        exact (inner_conj hu a v hp _ e ht).symm
      exact ⟨j' l.1,j' l.2⟩
    refine ⟨fun s => conj (L s),?_,?_⟩
    · filter_upwards [h,r] with t b f
      apply (continuous_star.continuousAt.tendsto.comp b).congr
      intro e
      change conj (mixDifference p (i t) (j t) true (!a) (-v) e) = _
      rw [mixDifference,mixDifference,integral_flip hp a v f,integral_flip hp a v f,map_sub]
    · simpa only [map_zero] using
        (show Tendsto (fun u => conj (L u)) pos0 (𝓝 (conj 0)) from
          continuous_star.continuousAt.tendsto.comp k)
  · exact positive hp ha hR hi hj a v

end MWZ.General
