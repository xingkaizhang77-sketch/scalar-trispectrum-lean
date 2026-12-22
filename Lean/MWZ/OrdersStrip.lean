module
public import MWZ.OrdersAngular
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

set_option maxHeartbeats 800000
lemma pointwise_tail (w : ℝ) (i j k n : ℕ) (z : ℂ) (h : ℝ) {v y : ℝ}
    (hv : 0 < v) (hy : 0 < y) (hi : i+k = n+4) :
    mono w i j z h v y - jet w i j k z h v y =
      (h:ℂ)^(n+5) * ((-z)^(k+1)/k.factorial) * (v:ℂ)^(s w+4+n) *
        (radial (n+j+1) z y * Ordered.E k (-z*↑(h*v)*y)) := by
  have vn := ofReal_ne_zero.mpr hv.ne'
  have yn := ofReal_ne_zero.mpr hy.ne'
  have e : (v:ℂ)^(s w+4+n) = (v:ℂ)^(s w-1)*(v:ℂ)^(n+5) := by
    rw [← cpow_natCast,← cpow_add _ _ vn];push_cast;ring_nf
  unfold mono jet
  rw [remainder k (-z*↑(h*v*y)),e,Ordered.weight,radial,ofReal_mul (h*v),
    ← mul_assoc (-z) (↑(h*v):ℂ) ↑y]
  push_cast
  have s' : n+5=i+k+1 := by omega
  have ypow : (y:ℂ)^(n+j+1) = (y:ℂ)^(i+k+1)*(y:ℂ)^j/(y:ℂ)^4 := by
    apply (eq_div_iff (pow_ne_zero _ yn)).mpr
    rw [← pow_add,← pow_add,show n+j+1+4=i+k+1+j by omega]
  rw [ypow,s']
  ring_nf


def coeff (n k : ℕ) (z : ℂ) (h : ℝ) := (h:ℂ)^(n+5) * ((-z)^(k+1)/k.factorial)
def order (w : ℝ) (j : ℕ) := (j:ℂ)-3-s w
def strip (h b : ℝ) := {z : ℝ×ℝ | h*z.1*z.2≤b}
def tall (h b : ℝ) := strip h b ∩ {z | 1<z.2}
def short (h b : ℝ) := strip h b ∩ {z | z.2≤1}

lemma ms (h b : ℝ) : MeasurableSet (strip h b) :=
  measurableSet_le ((measurable_const.mul measurable_fst).mul measurable_snd) measurable_const
lemma mt (h b : ℝ) : MeasurableSet (tall h b) :=
  (ms h b).inter (measurableSet_lt measurable_const measurable_snd)
lemma mc (h b : ℝ) : MeasurableSet (short h b) :=
  (ms h b).inter (measurableSet_le measurable_snd measurable_const)

variable {i k n : ℕ} {h b : ℝ} {z : ℂ}

lemma factored (w : ℝ) (j : ℕ) (z : ℂ) (h : ℝ) {v y : ℝ}
    (hv : 0<v) (hy : 0<y) (hi : i+k=n+4) :
    delta w i j k z h (v,y) =
      coeff n k z h * InIn.M (order w j) z y * ((y:ℂ) * leg w n k z h (v*y)) := by
  have yn := ofReal_ne_zero.mpr hy.ne'
  have d : (y:ℂ)^(order w j-1) * (y:ℂ) * (y:ℂ)^(s w+4+n) = (y:ℂ)^(n+j+1) := by
    rw [← cpow_natCast, show (y:ℂ)^(order w j-1)*(y:ℂ)=(y:ℂ)^(order w j-1+1) by rw [cpow_add _ _ yn,cpow_one],← cpow_add _ _ yn]
    unfold order
    push_cast
    ring_nf
  rw [delta,pointwise_tail w i j k n z h hv hy hi,leg,ofReal_mul v y,
    mul_cpow_ofReal_nonneg hv.le hy.le,radial,← d,ofReal_mul,
    show -z*((h:ℂ)*v)*y = -z*h*((v:ℂ)*y) by ring,InIn.M]
  unfold coeff
  ring

lemma first (w : ℝ) (j : ℕ) (z : ℂ) {y : ℝ}
    (hh : 0<h) (hb : 0<b) (lh : b<h) (hy : 1<y) (hi : i+k=n+4) :
    (∫ v, (tall h b).indicator (delta w i j k z h) (v,y) ∂Ordered.interval) =
      coeff n k z h * InIn.M (order w j) z y * narrow w n k z h b := by
  have py : 0<y := by linarith
  have u : 0<b/h/y := by positivity
  have g : b/h/y≤1 := (div_le_one py).mpr (((div_lt_one hh).mpr lh).trans hy).le
  let H := fun v : ℝ => coeff n k z h * InIn.M (order w j) z y * ((y:ℂ) * leg w n k z h (v*y))
  have rel : (fun v => (tall h b).indicator (delta w i j k z h) (v,y))
      =ᵐ[Ordered.interval] (Ioc 0 (b/h/y)).indicator H := by
    filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with v hv
    have r : (v,y) ∈ tall h b ↔ v ∈ Ioc 0 (b/h/y) := by
      simp only [tall,strip,mem_inter_iff,mem_ofPred_eq,mem_Ioc,hy,hv.1,and_true,true_and,
        le_div_iff₀ py,le_div_iff₀ hh]
      ring_nf
    by_cases a : (v,y) ∈ tall h b
    · rw [indicator_of_mem a,indicator_of_mem (r.mp a)]
      exact factored w j z h hv.1 py hi
    rw [indicator_of_notMem a,indicator_of_notMem (fun x => a (r.mpr x))]
  rw [integral_congr_ae rel, Ordered.interval, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right g)]
  unfold H narrow
  rw [← intervalIntegral.integral_of_le u.le,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← Complex.real_smul,
    intervalIntegral.smul_integral_comp_mul_right (leg w n k z h),zero_mul,div_mul_cancel₀ _ py.ne',
    intervalIntegral.integral_of_le (div_pos hb hh).le]

lemma tall_factor (w : ℝ) (j : ℕ) (hz : 0<z.re)
    (hh : 0<h) (hb : 0<b) (lh : b<h) (hi : i+k=n+4) :
    (∫ p, (tall h b).indicator (delta w i j k z h) p ∂planeMeasure) =
      coeff n k z h * outer (order w j) z * narrow w n k z h b := by
  have f := (int_delta w i j k n hz hh.le hi).indicator (mt h b)
  rw [planeMeasure,integral_prod_symm _ f,outer,← integral_const_mul,← integral_mul_const]
  have u : Ioi (0:ℝ) ∩ Ioi (1:ℝ) = Ioi 1 := inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one)
  conv_rhs => rw [← u,← setIntegral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with y
  by_cases a : y ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem a]
    exact first w j z hh hb lh a hi
  rw [indicator_of_notMem a]
  have o (v : ℝ) : (v,y) ∉ tall h b := fun d => a d.2
  simp only [indicator_of_notMem (o _),integral_zero]

end MWZ.Orders.Sector
