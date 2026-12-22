module
public import MWZ.HardPairLimit
public import Clock.CommonLate
public import Mathlib.MeasureTheory.Integral.Pi

/-! Estimates in the original variables. The index n counts powers of
sqrt(-η) BEFORE the vertex measure a⁴ dη. The whole negative time axis
is allowed, but the integrability result fixes the lower endpoint. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original

abbrev rootTime (x : ℝ) := Real.sqrt (-x)
structure Falls (n : ℕ) (f : Wave) : Prop where
  reg : Reg f
  est : f =O[future] fun x => (rootTime x)^n

variable {n m : ℕ} {f g : Wave}

lemma Falls.const (c : ℂ) : Falls 0 (fun _ => c) :=
  ⟨continuousOn_const, by simp only [pow_zero]; exact isBigO_const_const _ one_ne_zero _⟩

lemma Falls.scale (h : Falls n f) (c : ℂ) : Falls n (fun t => c*f t) :=
  ⟨continuousOn_const.mul h.reg, h.est.const_mul_left c⟩

lemma Falls.add (h : Falls n f) (j : Falls n g) : Falls n (fun t => f t + g t) :=
  ⟨h.reg.add j.reg,h.est.add j.est⟩
lemma Falls.sub (h : Falls n f) (j : Falls n g) : Falls n (fun t => f t - g t) :=
  ⟨h.reg.sub j.reg,h.est.sub j.est⟩
lemma Falls.mul (h : Falls n f) (j : Falls m g) : Falls (n+m) (fun t => f t * g t) :=
  ⟨h.reg.mul j.reg,by simpa only [pow_add] using h.est.mul j.est⟩
lemma Falls.bar (h : Falls n f) : Falls n (fun t => conj (f t)) := by
  refine ⟨h.reg.star,?_⟩
  obtain ⟨C,b⟩ := h.est.bound
  apply IsBigO.of_bound C
  filter_upwards [b] with x hx
  rw [RCLike.norm_conj]
  exact hx

lemma Falls.weaken (h : Falls n f) (l : m ≤ n) : Falls m f := by
  refine ⟨h.reg,h.est.trans ?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with t ht
  rw [one_mul,Real.norm_of_nonneg (by unfold rootTime; positivity),
    Real.norm_of_nonneg (by unfold rootTime; positivity)]
  exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [ht.1])) l

lemma Falls.quadratic (h : Reg f) (q : quad f) : Falls 4 f := by
  refine ⟨h,q.congr' (EventuallyEq.rfl) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold rootTime
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (neg_nonneg.mpr (mem_Iio.mp ht).le), neg_sq]

lemma controlled (h : Reg f) (b : Controlled (-1) f) : Falls 3 f := by
  obtain ⟨C,_,H⟩ := b
  refine ⟨h,IsBigO.of_bound C ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with t ht
  unfold rootTime
  rw [Real.norm_of_nonneg (by positivity), show (Real.sqrt (-t))^3 = Real.sqrt ((-t)^3) by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt (-t))^3),pow_right_comm,Real.sq_sqrt (neg_nonneg.mpr ht.2.le)]]
  exact H t ht.1.le ht.2

lemma phase (l : ℝ) : Falls 0 (power (ix l)) :=
  ⟨fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt,
    by simpa only [pow_zero] using phase_bounded l⟩

def measureVertex (f : Wave) : Wave := fun t => f t / (t:ℂ)^4

/-- At worst |η|^(-1/2), including the factor a⁴. -/
lemma Falls.integrable (h : Falls 7 f) {a : ℝ} (ha : a < 0) :
    IntegrableOn (measureVertex f) (Ioo a 0) := by
  have reg : Reg (measureVertex f) := h.reg.div (continuous_ofReal.pow 4).continuousOn
    (fun t ht => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))
  obtain ⟨C,c,hc⟩ := h.est.exists_pos
  obtain ⟨b,hb,B⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hc.bound
  let d := max a b
  have hd : d < 0 := max_lt ha hb
  rw [← Ioc_union_Ioo_eq_Ioo (le_max_left a b) hd]
  apply IntegrableOn.union
  · exact ((reg.mono (show Icc a d ⊆ Iio 0 from fun _ ht => ht.2.trans_lt hd)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have j : IntervalIntegrable (fun t : ℝ => C*(-t)^(-(1/2:ℝ))) volume d 0 := by
      have p := (intervalIntegral.intervalIntegrable_rpow' (a := -d) (b := 0)
        (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
      simpa only [zero_sub,neg_neg,neg_zero] using p.const_mul C
    have J := (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mp j
    apply Integrable.mono' J ((reg.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have ht' : 0 < -t := neg_pos.mpr ht.2
    have v : ‖f t‖ ≤ C * ‖rootTime t ^ 7‖ := B ⟨(le_max_right a b).trans_lt ht.1,ht.2⟩
    unfold rootTime at v
    rw [Real.norm_of_nonneg (by positivity)] at v
    rw [measureVertex,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2,
      Real.rpow_neg ht'.le,← Real.sqrt_eq_rpow,div_le_iff₀ (by positivity)]
    apply v.trans
    have z := Real.sqrt_pos.mpr ht'
    rw [show (-t)^4 = (Real.sqrt (-t))^8 by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt ht'.le]]
    exact le_of_eq (by field_simp)

end MWZ.Original
