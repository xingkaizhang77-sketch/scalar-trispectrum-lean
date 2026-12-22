module
public import MWZ.ExchangeUnit
public import MWZ.TiltMeasure
/-! A genuine fixed-momentum finite part for the contact reference.
The two integration endpoints are released at fixed k. The resulting
term is lower order after the prescribed soft normalization. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReference
open Clock.Bulk.SoftRetarded MWZ.Window MWZ.External MWZ.Triad MWZ.Spectrum
variable {p : Model} {P : Bool → Wave} {x k : ℝ} (hp : Physical p P) (ha : p.α ≠ 0)

def fpTest (p : Model) (t : ℝ) := ref p 1 t - residue p / t
def constant (p : Model) := (∫ t in Iic (-1:ℝ), ref p 1 t) + ∫ t in (-1:ℝ)..0, fpTest p t

include hp ha

lemma reg : Reg (ref p 1) := by
  have l : Reg (Bulk.power (ix p.l)) :=
    fun t ht => (power_deriv _ _ ht).continuousAt.continuousWithinAt
  have a : Reg (ExchangeReference.both p 1) := by
    apply ((hp.growth true).1.sub (hp.growth false).1).congr
    intro t ht
    rw [ExchangeReference.both,raw_eq hp ha true ht,raw_eq hp ha false ht,sub_sub_sub_cancel_right]
    rfl
  exact (l.div (continuous_ofReal.pow 4).continuousOn
    (fun _ ht => pow_ne_zero 4 (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))).mul a

lemma early : IntegrableOn (ref p 1) (Iic (-1)) := by
  have g (b : Bool) : ∃ C : ℝ, ∀ t : ℝ, t<0 → ‖centered p b t 1‖ ≤ C * ‖Bulk.power (3/2) t‖ := by
    obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth b) (hp.asymptote b)
    refine ⟨‖Triad.factor p p.m‖+‖Triad.factor p (-p.m)‖+C,?_⟩
    intro t ht
    have w (v : ℝ) : ‖Bulk.power (Δ v) t‖=‖Bulk.power (3/2) t‖ := by
      rw [Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
        norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]; simp [Δ,ix]
    rw [resolve hp ha rfl b ht one_pos,softError_eq _ _ _ _ one_pos ht,one_mul]
    simp only [tone,ofReal_one,one_cpow,one_mul]
    apply (norm_add_le _ _).trans
    rw [add_mul,add_mul]
    apply add_le_add
    · apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,w,w]
    · rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h _ ht) (norm_nonneg _)
  obtain ⟨A,a⟩ := g true
  obtain ⟨B,b⟩ := g false
  have hn : (-1:ℝ)<0 := by norm_num
  have h := (ExchangeDirect.reference p.l (N := 1) hn).norm.const_mul (A+B)
  apply h.mono' (((reg hp ha).mono (Iic_subset_Iio.mpr hn)).aestronglyMeasurable measurableSet_Iic)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have n := (mem_Iic.mp ht).trans_lt hn
  simp only [ref,ExchangeReference.both,norm_mul,mul_one]
  rw [mul_left_comm,add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (a t n) (b t n))) (norm_nonneg _)

lemma late : IntervalIntegrable (fpTest p) volume (-1) 0 := by
  have d : Reg (fpTest p) := (reg hp ha).sub
    (continuousOn_const.div continuous_ofReal.continuousOn (fun _ h => ofReal_ne_zero.mpr (mem_Iio.mp h).ne))
  obtain ⟨C,hC,e⟩ := (logarithm hp ha).exists_pos
  obtain ⟨y,hy,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e.bound
  apply (d.mono (InIn.negInterval (by norm_num : (-1:ℝ)<0) hy)).intervalIntegrable.trans
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (mem_Iio.mp hy).le).mpr
  have i : IntegrableOn (fun _ => C) (Ioo y 0) := integrableOn_const measure_Ioo_lt_top.ne
  apply i.mono' ((d.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h : ‖ExchangeReference.both p 1 t - Bulk.power (ix (-p.l)) t * (t:ℂ)^3 * residue p‖ ≤
      C * ‖t^4‖ := w ht
  have q : Bulk.power (ix p.l) t * Bulk.power (ix (-p.l)) t = 1 := by
    rw [Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht.2).ne')]
    simp [ix]
  rw [show fpTest p t = Bulk.power (ix p.l) t *
      (ExchangeReference.both p 1 t - Bulk.power (ix (-p.l)) t * (t:ℂ)^3 * residue p)/(t:ℂ)^4 by
        rw [fpTest,ref]; field_simp [ofReal_ne_zero.mpr ht.2.ne]
        linear_combination (t:ℂ)^3 * residue p * q]
  rw [norm_div,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht.2),
    norm_pow,norm_real,div_le_iff₀ (pow_pos (norm_pos_iff.mpr ht.2.ne) _)]
  simpa [ix] using h

lemma subtract_log (hx : x<0) :
    (∫ t in (-1:ℝ)..x, fpTest p t) = (∫ t in (-1:ℝ)..x, ref p 1 t) - residue p*Real.log (-x) := by
  have d := InIn.negInterval (by norm_num : (-1:ℝ) < 0) hx
  have a : IntervalIntegrable (fun t : ℝ => residue p / (t:ℂ)) volume (-1) x :=
    (continuousOn_const.div continuous_ofReal.continuousOn
      (fun t ht => ofReal_ne_zero.mpr (mem_Iio.mp (d ht)).ne)).intervalIntegrable
  unfold fpTest
  rw [intervalIntegral.integral_sub (((reg hp ha).mono d).intervalIntegrable) a]
  simp_rw [div_eq_mul_inv,← ofReal_inv,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,integral_inv_of_neg (by norm_num : (-1:ℝ)<0) hx]
  rw [show x / -1 = -x by ring]

lemma unit_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}
    (u : Tendsto a l atBot) (v : Tendsto b l future) :
    Tendsto (fun i => (∫ t in a i..b i, ref p 1 t) - residue p*Real.log (-(b i))) l
      (𝓝 (constant p)) := by
  have r := intervalIntegral_tendsto_integral_Iic _ (early hp ha) u
  have d : (-1:ℝ)<0 := by norm_num
  have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1:ℝ))
    (b₂ := 0) (a := (-1:ℝ)) (f := fpTest p) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right d.le] using late hp ha)).tendsto
  have t := (e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT d))).comp v
  apply (r.add t).congr'
  filter_upwards [u.eventually (eventually_lt_atBot 0),v.eventually
    (eventually_mem_set.mpr self_mem_nhdsWithin)] with i ha' hb
  simp only [Function.comp_apply]
  rw [subtract_log hp ha hb,← add_sub_assoc,intervalIntegral.integral_add_adjacent_intervals
    (((reg hp ha).mono (InIn.negInterval ha' d)).intervalIntegrable)
    (((reg hp ha).mono (InIn.negInterval d hb)).intervalIntegrable)]

def finite (p : Model) (k : ℝ) (w : ℝ × ℝ) :=
  (∫ t in w.1..w.2, ref p k t) - factor p k * residue p * Real.log (-w.2)

theorem contact_limit (hk : 0<k) :
    Tendsto (finite p k) Tilt.ends (𝓝 (contact p (constant p) (residue p) k)) := by
  have b : Tendsto (fun w : ℝ × ℝ => k*w.2) Tilt.ends future := by
    have u : Tendsto Prod.snd Tilt.ends future := tendsto_snd
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (u.mono_right nhdsWithin_le_nhds).const_mul k
    filter_upwards [Tilt.allowed_ends] with w hw
    exact mul_neg_of_pos_of_neg hk hw.2
  have a : Tendsto (fun w : ℝ × ℝ => k*w.1) Tilt.ends atBot :=
    (tendsto_const_mul_atBot_of_pos hk).mpr tendsto_fst
  apply (((unit_limit hp ha a b).add_const (residue p * Real.log k)).const_mul (factor p k)).congr'
  filter_upwards [Tilt.allowed_ends] with w hw
  rw [finite,scale_interval hp hw.1 hw.2 hk,← mul_neg,Real.log_mul hk.ne'
    (neg_pos.mpr hw.2).ne',ofReal_add]
  ring

def readout (p : Model) (k : ℝ) := limUnder Tilt.ends (finite p k)

theorem contact_absent {v : ℝ} (hv : v ≠ 0) :
    Tendsto (sample v (readout p)) pos0 (𝓝 0) := by
  apply identify (B := 0) hv
  apply (absent p (constant p) (residue p)).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  simp [readout,(contact_limit hp ha (mem_Ioi.mp hk)).limUnder_eq]
end MWZ.ExchangeReference
