module
public import MWZ.ExchangeCubic
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReference
open Clock.Bulk.SoftRetarded
variable {k l m t : ℝ} {u v du dv F G : Wave}

lemma to_quad (h : quartic F) : quad F := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with x hx
  rw [one_mul,norm_pow,norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (by rw [Real.norm_eq_abs,abs_of_neg hx.2]; linarith [hx.1])
    (by decide)

lemma half_quartic (hu : Free k (Δ m) u du) (hv : Free k (Δ m) v dv) (hm : m ≠ 0)
    (h : quartic F) :
    quartic (fun x => u x * (∫ t in x..0, density v F t)) := by
  obtain ⟨C,hC,uC⟩ := h.exists_pos
  obtain ⟨b,hb,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp uC.bound
  obtain ⟨A,hA,a⟩ := (free_control hu hm b).1
  obtain ⟨B,hB,d⟩ := (free_control hv hm b).1
  apply IsBigO.of_bound (A*(B*C))
  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
  have hp := neg_pos.mpr hx.2
  have g : ‖∫ t in x..0, density v F t‖ ≤ ∫ _ in x..(0:ℝ), B*C*Real.sqrt ((-x)^3) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx.2.le _ intervalIntegrable_const
    apply Eventually.of_forall
    intro y hy
    rcases hy.2.eq_or_lt with e|e
    · subst y; simp only [density,ofReal_zero,zero_pow (by decide : 4 ≠ 0),div_zero,norm_zero]
      positivity
    have q := w (show y ∈ Ioo b 0 from ⟨hx.1.trans hy.1,e⟩)
    have a₀ := d y (hx.1.trans hy.1).le e
    unfold density
    rw [norm_div,norm_mul,norm_pow,norm_real]
    change ‖F y‖ ≤ C * ‖y^4‖ at q
    rw [norm_pow] at q
    apply (div_le_div_of_nonneg_right (mul_le_mul a₀ q (norm_nonneg _) (by positivity))
      (by positivity : 0 ≤ ‖y‖^4)).trans
    rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr e.ne)),
      mul_right_comm B]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (pow_le_pow_left₀ (neg_pos.mpr e).le (neg_le_neg hy.1.le) _)) (by positivity)
  rw [intervalIntegral.integral_const,sub_eq_add_neg,zero_add,smul_eq_mul] at g
  rw [norm_mul]
  apply (mul_le_mul (a x hx.1.le hx.2) g (norm_nonneg _) (by positivity)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x^4)]
  exact le_of_eq (by linear_combination (-x)*A*B*C*Real.sq_sqrt (pow_nonneg hp.le 3))

lemma tail_quartic (L : Kernel k (Δ m)) (hm : m ≠ 0) (h : quartic F) :
    quartic (tail L F) :=
  (half_quartic L.hv L.hu hm h).sub (half_quartic L.hu L.hv hm h)

lemma tail_sub (L : Kernel k (Δ m)) (hm : m ≠ 0) (hr : Reg F) (hs : Reg G)
    (a : quad F) (b : quad G) (ht : t<0) :
    tail L (F-G) t = tail L F t - tail L G t := by
  have x (f : Wave) : density f (F-G) = fun t => density f F t - density f G t := by
    funext t
    simp only [density,Pi.sub_apply]
    ring
  rw [SoftRetarded.tail,SoftRetarded.tail,SoftRetarded.tail,x,x,intervalIntegral.integral_sub (density_int L.hu hm hr a ht)
    (density_int L.hu hm hs b ht),intervalIntegral.integral_sub (density_int L.hv hm hr a ht)
    (density_int L.hv hm hs b ht)]
  ring

lemma controlled_zero (h : Controlled (-1) F) : Tendsto F future (𝓝 0) := by
  obtain ⟨C,_,p⟩ := h
  have d : Continuous (fun t => C*Real.sqrt ((-t)^3)) := by fun_prop
  apply squeeze_zero_norm' _ (show Tendsto (fun t => C*Real.sqrt ((-t)^3)) future (𝓝 0) from
    by simpa using (d.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with x hx
  exact p x hx.1.le hx.2

lemma flux₃ (hu : Free (↑(1:ℝ)) (Δ m) u du) (hm : m ≠ 0) (l : ℝ) :
    Tendsto (bracket (cubeSol l m) u du) future (𝓝 0) := by
  obtain ⟨a,b⟩ := free_control hu hm (-1)
  have r := (((controlled_zero a).const_mul (ix (-l)+3)).sub (controlled_zero b)).mul_const (χ₃ l m)
  simp only [mul_zero,sub_zero,zero_mul] at r
  apply squeeze_zero_norm' _ (show Tendsto _ future (𝓝 0) from by simpa using r.norm)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have j : ‖power (ix (-l)) x‖ = 1 := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp hx))]
    simp [ix]
  rw [show bracket (cubeSol l m) u du x = power (ix (-l)) x *
      (((ix (-l)+3)*u x - Bulk.logDeriv du x)*χ₃ l m) by
        simp only [bracket,cubeSol,Bulk.logDeriv]
        field_simp [ofReal_ne_zero.mpr (mem_Iio.mp hx).ne]
       ,norm_mul,j,one_mul,norm_mul]

lemma match_tail (L : Kernel (↑(1:ℝ)) (Δ m)) (hm : m ≠ 0) (l : ℝ)
    (h : quad (force₃ l m)) (ht : t<0) :
    SoftRetarded.tail L (force₃ l m) t = (cubeSol l m).f t := by
  have a {U V : Wave} (hu : Free (↑(1:ℝ)) (Δ m) U V) :
      (∫ y in t..0, density U (force₃ l m) y) = -bracket (cubeSol l m) U V t := by
    have q := density_int hu hm (cubeSol l m).cf h ht
    have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := t)
      (b₂ := 0) (a := t) (f := density U (force₃ l m)) (μ := volume)
      (measure_singleton 0) (by simpa [max_eq_right ht.le] using q)).tendsto
    apply tendsto_nhds_unique (e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht)))
    have b := (flux₃ hu hm l).sub_const (bracket (cubeSol l m) U V t)
    rw [zero_sub] at b
    apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (bracket_diff (cubeSol l m) hu t x ht hx).symm
  rw [SoftRetarded.tail,a L.hu,a L.hv]
  unfold bracket
  field_simp [ofReal_ne_zero.mpr ht.ne]
  linear_combination (cubeSol l m).f t * L.wr t ht
end MWZ.ExchangeReference
