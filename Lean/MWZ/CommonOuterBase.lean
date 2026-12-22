module
public import MWZ.CommonSourcePair
public import MWZ.CommonBCExact
/-! Common observation time. Integrable remainder of a single outer leg
after removing the two singular Frobenius monomials. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open BD.Schlafli

def approx (p : Model) (a : Bool) (k x : ℝ) :=
  (if a then I else 1) * Split.psi k p.m (!a) x

lemma pw (s : ℂ) : Bulk.Reg (Bulk.power s) :=
  fun x hx => (power_deriv s x hx).continuousAt.continuousWithinAt

lemma approx_reg (p : Model) (a : Bool) (hk : 0<k) : Bulk.Reg (approx p a k) := by
  have z : Bulk.Reg (fun x => ∑ u : Bool, Split.amp k p.m (!a) u *
      Bulk.power (Δ (index p.m u)) x) :=
    continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (pw _)
  exact (continuousOn_const.mul z).congr fun _ hx =>
    congrArg (_ * ·) (Split.power_decompose hk hx (!a))

lemma err (p : Model) (a : Bool) (k x : ℝ) :
    ‖rightMode p a k x - approx p a k x‖ = ‖Bulk.power (3/2) x‖ *
      ‖outgoing p.m (-k*x) - BD.Schlafli.leading p.m (-k*x)‖ := by
  rw [← norm_mul, mul_sub]
  change _ = ‖BD.Schlafli.mode k p.m x - approxMode k p.m x‖
  cases a <;> simp [rightMode,approx,Split.psi,← mul_sub,← map_sub]

lemma err_int (p : Model) (a : Bool) (hk : 0<k) :
    IntegrableOn (fun t : ℝ => Bulk.power (ix p.l) t *
        (rightMode p a k t - approx p a k t) / (t:ℂ)^4) (Iio 0) := by
  have reg := factor_reg (pw (ix p.l)) ((field_reg p a hk).2.sub (approx_reg p a hk))
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,bound⟩ := Late.global_quad hm
  obtain ⟨B,hB,global⟩ := global_bound hm
  have neg {t : ℝ} (ht : t<0) := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  have h : (-1:ℝ) < 0 := by norm_num
  rw [show Iio (0:ℝ) = Iic (-1) ∪ Ioo (-1) 0 from by
    ext t;simp, integrableOn_union]
  constructor
  · apply ((ExchangeDirect.reference p.l (N := 1) h).norm.mul_const (B+B)).mono'
      ((reg.mono (Iic_subset_Iio.mpr h)).aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have f := global _ (neg ((mem_Iic.mp ht).trans_lt h))
    simp only [density, Pi.sub_apply, norm_div,norm_mul,err,mul_one]
    rw [← mul_assoc,← div_mul_eq_mul_div,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add f.1 f.2)) (by positivity)
  have j : IntervalIntegrable (fun t : ℝ => (-t)^(-(1/2:ℝ))) volume (-1) 0 := by
    simpa only [zero_sub,neg_neg,neg_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := (1:ℝ)) (b := 0)
        (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left 0
  apply (((intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).mp j).const_mul (A*k^2)).mono'
    ((reg.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have u := neg_pos.mpr ht.2
  simp only [density, Pi.sub_apply]
  rw [norm_div,norm_mul,err,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos u,
     norm_cpow_eq_rpow_re_of_pos u,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
  norm_num [ix]
  rw [← neg_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _ (neg ht.2))
    (show 0 ≤ (-t)^(3/2:ℝ) by positivity)) (show 0 ≤ (-t)^4 by positivity)).trans ?_
  rw [show A * (-k*t)^2 = A*k^2*(-t)^2 by ring, mul_left_comm, mul_div_assoc,
    ← Real.rpow_natCast (-t) 2, ← Real.rpow_natCast (-t) 4, ← Real.rpow_add u, ← Real.rpow_sub u]
  norm_num


def outer (p : Model) (a : Bool) (k e : ℝ) (L : Wave) (x : ℝ) :=
  damping e (-x) * L x * rightMode p a k x / (x:ℂ)^4

def ref (p : Model) (a : Bool) (k : ℝ) (N : ℂ) (x : ℝ) :=
  -MWZ.sign a*N*(Bulk.power (ix p.l) x * approx p a k x / (x:ℂ)^4)

def Good (p : Model) (a : Bool) (k e : ℝ) (L : Wave) (N : ℂ) :=
  IntegrableOn (outer p a k e L - ref p a k N) (Iio 0)

lemma good (p : Model) (a : Bool) (hk : 0 < k) (he : 0 < e)
    (h : quad (fun t => U t * V t * Y t - N))
    (hu : linearGrowth U) (hv : linearGrowth V) (ht : linearGrowth Y) :
    Good p a k e (fun t => -MWZ.sign a * Bulk.power (ix p.l) t * (U t*V t*Y t)) N := by
  obtain ⟨B,_,g⟩ := global_bound (Action.mu_pos p.principal).ne'
  let S := ExchangeDirect.subtracted p.l e U V Y N
  have r : Bulk.Reg S := by
    have d : Continuous (fun t => damping e (-t)) := by unfold damping;fun_prop
    exact ((pw _).mul ((d.continuousOn.mul ((hu.1.mul hv.1).mul ht.1)).sub
      continuousOn_const)).div (continuous_ofReal.pow 4).continuousOn
       (fun _ hy => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))
  have u : IntegrableOn (fun t => S t * rightMode p a k t) (Iio 0) := by
    apply ((ExchangeDirect.envelope p.l h he hu hv ht).norm.mul_const B).mono'
      ((r.mul (field_reg p a hk).2).aestronglyMeasurable measurableSet_Iio)
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht'
    have m : ‖rightMode p a k t‖ = ‖Bulk.power (3/2) t‖ * ‖outgoing p.m (-k*t)‖ := by
      cases a <;> simp [rightMode,BD.Schlafli.mode]
    rw [Pi.mul_apply,norm_mul,m,norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (g _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht')).1 (norm_nonneg _)) (norm_nonneg _)
  apply ((u.add ((err_int p a hk).const_mul N)).const_mul (-MWZ.sign a)).congr
  exact .of_forall fun t => by simp only [S,ExchangeDirect.subtracted,Pi.add_apply, Pi.sub_apply,outer,ref];ring

end MWZ.CommonOuter
