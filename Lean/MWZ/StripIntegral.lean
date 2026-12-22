module
public import MWZ.StripAttach
/-! Integrate the cubic term exactly. The constants in the fourth-order bound are independent of the future endpoint. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

def osc (v : ℝ) (t : ℝ) := Bulk.power (Δ v) t
def area (v : ℝ) (F : Row) (z : ℝ × ℝ) :=
  ∫ t in z.1..z.2, density (osc v) (fun x => F (x,z.2)) t
def mono (v : ℝ) (A : ℂ) (z : ℝ × ℝ) :=
  A / Δ v * (osc v z.2 - osc v z.1)
def regular (F : Row) := ∀ d : ℝ, d<0 → Reg (fun x => F (x,d))
lemma osc_reg (v : ℝ) : Reg (osc v) :=
  fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
lemma product (v l : ℝ) {t : ℝ} (h : t<0) :
    osc (v+l) t = Bulk.power (Δ v) t * Bulk.power (ix l) t := by
  have r : Δ (v+l) = Δ v + ix l := by simp [Δ,ix];ring
  rw [osc,r,Bulk.power,Bulk.power,Bulk.power,cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr h).ne')]

lemma integrand (v : ℝ) {F : Row} (g : regular F) {z : ℝ × ℝ} (h : z.1<0 ∧ z.2<0) :
    IntervalIntegrable (density (osc v) (fun x => F (x,z.2))) volume z.1 z.2 :=
  ((density_cont (Trace.free v) (g z.2 h.2)).mono (negInterval h.1 h.2)).intervalIntegrable
lemma cube_reg (A : ℂ) : regular (fun z => A*(z.1:ℂ)^3) :=
  fun _ _ => continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 3)
lemma cube (v : ℝ) (A : ℂ) {z : ℝ × ℝ} (h : z.1<0 ∧ z.2<0) :
    area v (fun r => A*(r.1:ℂ)^3) z = mono v A z := by
  have c : Δ v ≠ 0 := by
    intro k
    have b := congrArg Complex.re k
    norm_num [Δ,ix] at b
  have m (t : ℝ) (ht : t ∈ uIcc z.1 z.2) :
      HasDerivAt (fun y => A / Δ v * osc v y)
      (density (osc v) (fun x => A*(x:ℂ)^3) t) t := by
    have f := mem_Iio.mp (negInterval h.1 h.2 ht)
    have n := ofReal_ne_zero.mpr f.ne
    apply ((power_deriv (Δ v) t f).const_mul (A / Δ v)).congr_deriv
    rw [density,osc]
    field_simp
  rw [area,intervalIntegral.integral_eq_sub_of_hasDerivAt m (integrand v (cube_reg A) h),mono,mul_sub]

lemma mag_osc (v : ℝ) {t : ℝ} (ht : t < 0) :
    ‖osc v t‖ = Real.sqrt ((-t)^3) := by
  have n := neg_pos.mpr ht
  rw [osc,Bulk.power,norm_cpow_eq_rpow_re_of_pos n,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul n.le]
  norm_num [Δ,ix]


variable (p : Model) (u : Bool) (l : ℝ) {F : Row} {A : ℂ}
lemma integrated (g : regular F) (h : jet F A) :
    let v := index p.m u + l
    rank 4 (fun z => Order.basis p u z.1 * (area v F z - mono v A z)) := by
  intro v
  obtain ⟨C,hC,E⟩ := (show (fun z => F z - A*(z.1:ℂ)^3) =O[sector] fun z => z.1^4 from h).exists_pos
  obtain ⟨s,hs,r,hr,m⟩ := mem_prod_iff.mp (eventually_inf_principal.mp E.bound)
  obtain ⟨y,hy,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  apply IsBigO.of_bound (‖deltaWeight p.m 1 u u‖*C)
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT hy),upper.eventually hr,
    upper.eventually self_mem_nhdsWithin,Strip.le] with z hz d n hle
  have H : z.1<0 ∧ z.2<0 := ⟨hz.2,n⟩
  let M := Real.sqrt ((-z.1)^3)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  rw [← cube v A H,area,area,← intervalIntegral.integral_sub
    (integrand v g H) (integrand v (cube_reg A) H),norm_mul]
  have sub : ‖∫ t in z.1..z.2, (density (osc v) (fun x => F (x,z.2)) t -
      density (osc v) (fun x => A*(x:ℂ)^3) t)‖ ≤ ∫ _t in z.1..z.2, M*C := by
    apply intervalIntegral.norm_integral_le_of_norm_le hle _ intervalIntegrable_const
    apply Eventually.of_forall
    intro t ht
    have f := ht.2.trans_lt H.2
    have j := m (show (t,z.2) ∈ s ×ˢ r from ⟨k ⟨hz.1.trans ht.1,f⟩,d⟩) ht.2
    have b : ‖osc v t‖ ≤ M := by
      rw [mag_osc v f]
      exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (neg_pos.mpr f).le (neg_le_neg ht.1.le) _)
    simp only [density,← sub_div,← mul_sub,norm_div,norm_mul,norm_pow,norm_real]
    simp only [norm_pow] at j
    rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr f.ne) 4)]
    simpa only [mul_assoc] using mul_le_mul b j (norm_nonneg _) hm
  apply (mul_le_mul_of_nonneg_left sub (norm_nonneg _)).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,Order.basis,norm_mul,norm_neg,
    ← osc,mag_osc _ H.1,Real.norm_of_nonneg (by positivity : 0 ≤ z.1^4)]
  change M * _ * _ ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show z.2-z.1 ≤ -z.1 by linarith [H.2]) (by positivity : 0≤ M*C)) (by positivity)).trans
  have b : M^2 = (-z.1)^3 := Real.sq_sqrt (pow_nonneg (neg_pos.mpr H.1).le _)
  apply le_of_eq
  linear_combination -z.1*‖deltaWeight p.m 1 u u‖*C*b
end MWZ.Strip
