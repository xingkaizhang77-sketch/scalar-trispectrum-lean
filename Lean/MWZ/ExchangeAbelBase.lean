module
public import MWZ.ExchangeAbelFlux
/-! Uniform low moments, and a strongly damped comparison
which determines the boundary derivative of the exact soft error. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum

variable {C : ℝ} {U V F : ℝ → Wave} {v z D : ℂ} {K : Wave} {n : ℕ}

structure Error (U : ℝ → Wave) (C : ℝ) : Prop where
  growth : ∀ q, 0<q → Growth (U q) (3/2) C
  zero : ∀ x : ℝ, x<0 → Tendsto (fun q => U q x) pos0 (𝓝 0)

lemma power_tail {b : ℝ} (hb : b < -1) :
    IntegrableOn (fun x : ℝ => (-x)^b) (Iic (-1)) := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr (integrableOn_Ioi_rpow_of_lt hb (by norm_num : (0:ℝ)<1/2))
  exact h.mono_set fun x hx => by change 1/2 < -x; linarith [mem_Iic.mp hx]

lemma low_tends {L : ℝ → Wave} {M : Wave} (n : ℕ)
    (hn : n ≤ 1) (hz : z.re=0)
    (a : ∀ᶠ q in pos0, Growth (L q) (3/2) C)
    (b : ∀ᶠ q in pos0, 0 ≤ (K q).re)
    (f : ∀ x : ℝ, x<0 → Tendsto (fun q => entry n z (K q) (L q) x) pos0 (𝓝 (M x))) :
    Tendsto (fun q => moment n z (K q) (L q)) pos0 (𝓝 (∫ x in Iic (-1:ℝ), M x)) := by
  have j : (n:ℝ)+z.re+3/2-↑(4:ℕ)< -1 := by
    have l : (n:ℝ)≤1 := by exact_mod_cast hn
    rw [hz]; norm_num; linarith
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (-x)^(↑n+z.re+3/2-↑(4:ℕ)))
  · exact a.mono fun _ s => ((cont_entry _ _ _ s.cont).mono
      (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic
  · filter_upwards [a,b] with q d e
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    apply (d.pw_bound hx n 4 z (K q)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (Real.rpow_nonneg (neg_pos.mpr (neg hx)).le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos e (neg hx).le))) d.pos
  · exact (power_tail j).const_mul C
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx using f x (neg hx)

lemma low_reads (h : Error U C) (hz : z.re=0) (hn : n≤1)
    (hK : ∀ q, (K q).re=0) (k : Tendsto K pos0 (𝓝 v)) :
    Reads (fun q e => moment n z (freq K q e) (U q)) 0 := by
  refine ⟨fun q => moment n z (K q) (U q),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    apply low_tends (K := freq K q) (M := entry n z (K q) (U q)) n hn hz
      (.of_forall fun _ => h.growth q hq)
    · filter_upwards [self_mem_nhdsWithin] with e he using (freq_pos hK q he).le
    intro x _
    have d : ContinuousAt (fun e => entry n z (freq K q e) (U q) x) 0 := by
      unfold entry pw freq
      fun_prop
    simpa only [freq,ofReal_zero,zero_add] using d.continuousWithinAt (s := Ioi 0) |>.tendsto
  · rw [← integral_zero (μ := volume.restrict (Iic (-1:ℝ))) (G := ℂ)]
    apply low_tends n hn hz
    · filter_upwards [self_mem_nhdsWithin] with q hq using h.growth q hq
    · exact .of_forall fun q => (hK q).ge
    intro x hx
    have m : Tendsto (fun q => pw n z (K q) x) pos0 (𝓝 (pw n z v x)) :=
      ((k.mul_const (x:ℂ)).cexp).const_mul _
    simpa only [entry,mul_zero,zero_div] using ((m.mul (h.zero x hx)).div_const ((x:ℂ)^4))

lemma anchor (h : Error U C) (n : ℕ) (z : ℂ) :
    Tendsto (fun q => moment n z 1 (U q)) pos0 (𝓝 0) := by
  let R := fun x : ℝ => C * (-x)^(3/2:ℝ)
  have c : Growth (fun t => ↑(R t)) (3/2) C := by
    have cp := (h.growth 1 one_pos).pos
    refine ⟨?_,cp,?_⟩
    · unfold R Bulk.Reg
      exact continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (continuous_neg.continuousOn.rpow_const
          fun _ hx => Or.inl (neg_pos.mpr (mem_Iio.mp hx)).ne'))
    · intro x hx
      simp only [norm_real,Real.norm_eq_abs,R]
      rw [abs_of_nonneg (mul_nonneg cp (Real.rpow_nonneg (neg_pos.mpr (neg hx)).le _))]
  have i := (c.integrable n z (show (0:ℝ)<(1:ℂ).re from one_pos)).norm
  rw [← integral_zero (μ := volume.restrict (Iic (-1:ℝ))) (G := ℂ)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ i
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simpa only [entry,mul_zero,zero_div] using
      (((h.zero x (neg hx)).const_mul (pw n z 1 x)).div_const ((x:ℂ)^4))
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact ((h.growth q hq).integrable _ _ (show (0:ℝ)<(1:ℂ).re from one_pos)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [entry,norm_div,norm_mul,norm_real,Real.norm_eq_abs]
    gcongr
    exact ((h.growth q hq).bound x hx).trans (le_abs_self (R x))
end MWZ.ExchangeAbel
