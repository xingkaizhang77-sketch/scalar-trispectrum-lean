module
public import MWZ.ExchangePinchFlux
/-! Cancellation at the common future end. The only surviving terms in
the SK difference contain an integral of the source gap up to zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeCharged (primi span leftMode rightMode carry free_pair gapWave field_bound)
open MWZ.ExchangeCarrier

lemma span_zero {U T S : Wave} (h : IntegrableOn (gapWave U T S) (Ioc (-1:ℝ) 0)) :
    Tendsto (span U T S) future (𝓝 0) := by
  have d : (-1:ℝ)<0 := by norm_num
  have w := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1:ℝ))
    (b₂ := 0) (a := (0:ℝ)) (f := gapWave U T S) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right d.le,intervalIntegrable_iff_integrableOn_Ioc_of_le d.le] using h)).tendsto
  have t := (w.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT d))).neg
  rw [intervalIntegral.integral_same,neg_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← intervalIntegral.integral_symm,intervalIntegral.integral_of_le (mem_Iio.mp hx).le]
  rfl

include s

lemma flip (hx : x<0) :
    primi (leftMode p false R) (F true) x = -primi (rightMode p true R) (F true) x := by
  have h := (carry (s.route true true).right (q:=0)
    (density_cont (free_pair p true s.pos).2.1 ((s.loc true).regular true 0)) hx).2.1
  have w : Tendsto (ExchangeCharged.weighted (leftMode p false R) (F true) x)
      pos0 (𝓝 (-primi (rightMode p true R) (F true) x)) := by
    apply h.neg.congr
    intro e
    simp [ExchangeCharged.weighted,density,ExchangeCharged.R,leftMode,rightMode,neg_div,integral_neg]
  exact w.limUnder_eq

def edge (p : Model) (R : ℝ) (F : Bool → Wave) (a : Bool) (x : ℝ) :=
  rightMode p a R x * span (leftMode p a R) (F a) (F (!a)) x

lemma gap (hx : x<0) :
    hard p R true F x-hard p R false F x = edge p R F true x-edge p R F false x := by
  rw [s.endformula true x hx,s.endformula false x hx]
  unfold edge
  simp only [Bool.not_true,Bool.not_false,flip s hx,show leftMode p true R = rightMode p false R by rfl,leftMode,rightMode,ite_true,
    Bool.false_eq_true,ite_false]
  ring

lemma scaled (v : ℝ) (a : Bool) :
    Tendsto (fun t => Bulk.power (Δ v) t / (t:ℂ)^3 * edge p R F a t) future (𝓝 0) := by
  obtain ⟨M,n,b⟩ := field_bound p
  have c : IntegrableOn (gapWave (leftMode p a R) (F a) (F (!a))) (Ioc (-1:ℝ) 0) :=
    (s.loc a).gapInt 0 (-1) neg_one_lt_zero
  have k := (span_zero c).norm.const_mul M
  rw [norm_zero,mul_zero] at k
  apply squeeze_zero_norm' _ k
  filter_upwards [self_mem_nhdsWithin] with t ht
  have y := neg_pos.mpr (mem_Iio.mp ht)
  rw [edge,← mul_assoc,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul,norm_div,Bulk.power,norm_cpow_eq_rpow_re_of_pos y,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_neg (mem_Iio.mp ht),show (Δ v).re=3/2 by norm_num [Δ,ix]]
  apply (mul_le_mul_of_nonneg_left (b a _ s.pos t ht).2 (by positivity)).trans_eq
  rw [← mul_assoc,div_mul_eq_mul_div,mul_comm _ M,div_mul_eq_mul_div,mul_assoc,
    ← Real.rpow_add y,show (3/2:ℝ)+3/2=↑(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [(mem_Iio.mp ht).ne]

lemma line_gap (v : ℝ) :
    Tendsto (fun t => Bulk.power (Δ v) t / (t:ℂ)^3 *
      (hard p R true F t-hard p R false F t)) future (𝓝 0) := by
  have k := (scaled s v true).sub (scaled s v false)
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [gap s ht,mul_sub]

end MWZ.ExchangePinch
