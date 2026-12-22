module
public import MWZ.ExchangeChargedMoments
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangePinch (W)
variable {p : Model} {P : Bool → Wave} {F : Wave} {v r t e : ℝ} {i : Vec}

lemma rightReg (r v : ℝ) (a : Bool) (h : Reg F) :
    Reg (Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f F) := by
  have u : Reg (Bulk.power (Δ v)) :=
    fun _ hx => (power_deriv _ _ hx).continuousAt.continuousWithinAt
  have k : Reg (fun t => -1/(t:ℂ)) := continuousOn_const.div continuous_ofReal.continuousOn
    fun _ hx => ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  exact (((k.pow 4).mul h).mul u).mul (Dyson.leg r a).cf

def product (r : ℝ) (F : Bool → Wave) (x : ℝ) :=
  F true x * (Dyson.leg r true).f x - F false x * (Dyson.leg r false).f x

theorem product_bound_end (hp : Physical p P) (c : Bool)
    (hr : 0<r) (ht : 0<t) (hi : 0<mag i) :
    (∀ b, Reg (source p c r t i b)) ∧
    ∃ B : ℝ, ∀ x ∈ Ioo (-1:ℝ) 0, ‖product r (source p c r t i) x‖ ≤ B * (-x)^2 := by
  let d := min r (min t (mag i))
  let D := max r (max t (mag i))
  have hd : 0<d := lt_min hr (lt_min ht hi)
  have hD : 0<D := hr.trans_le (le_max_left _ _)
  obtain ⟨C,b⟩ := Late.legs one_pos hd hD
  have z (x : ℝ) (hx : x∈Ioo (-1:ℝ) 0) := legBound hd one_pos b
    (t:=r) (by simp [d,D]) (x:=x) ⟨hx.1.le,hx.2⟩
  cases c
  · obtain ⟨S,_,m⟩ := source_bound p hd hD one_pos
    refine ⟨fun _ => src_reg p _,S*C+S*C,fun x hx => ?_⟩
    have j := m (r:=r) (t:=t) (u:=mag i) (by simp [d,D]) (by simp [d,D]) (by simp [d,D])
      x ⟨hx.1.le,hx.2⟩
    let F := Attach.sourceB p r t (mag i)
    have k : ‖(Dyson.leg r true).f x - (Dyson.leg r false).f x‖ ≤ C * (-x)^2 := by
      simpa using (z x hx true).2.2
    rw [show product r (source p false r t i) x =
      (F true x - F false x) * (Dyson.leg r true).f x +
        F false x * ((Dyson.leg r true).f x - (Dyson.leg r false).f x) by
          simp only [F,product,source,Bool.false_eq_true,ite_false];ring]
    exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of_le (j true).2 (z x hx true).1)
      (norm_mul_le_of_le (j false).1 k))).trans_eq (by ring)
  · have g (a) := quadC (i:=fun _ => i) (t:=fun _ => t) (D:=D) hp a hd
      ⟨fun _ => by simp [d,D],tendsto_const_nhds⟩
      ⟨fun _ => by simp [d,D],tendsto_const_nhds⟩
    obtain ⟨U,u⟩ := (g true).estimate _ one_pos
    obtain ⟨V,w⟩ := (g false).estimate _ one_pos
    refine ⟨fun a => (g a).reg 0,U*C+V*C,fun x hx => ?_⟩
    exact ((norm_sub_le _ _).trans (add_le_add (norm_mul_le_of_le (u 0 x hx) (z x hx true).1)
      (norm_mul_le_of_le (w 0 x hx) (z x hx false).1))).trans_eq (by ring)

theorem charged_weighted_int (hp : Physical p P) (ha : p.α≠0) (c : Bool)
    (hr : 0<r) (ht : 0<t) (hi : 0<mag i) (v : ℝ) (he : 0<e) :
    IntegrableOn (fun x => damping e (-x) * W r v (source p c r t i) x) (Iio 0) := by
  rw [show Iio (0:ℝ) = Iic (-1) ∪ Ioo (-1) 0 from by
    ext x;simp only [mem_Iio,mem_union,mem_Iic,mem_Ioo];constructor
    · exact fun h => (le_or_gt x (-1)).imp_right fun ht => ⟨ht,h⟩
    · rintro (u | u);exact u.trans_lt neg_one_lt_zero;exact u.2,integrableOn_union]
  constructor
  · have f (a) := rhs_past (F:=source p c r t i a) a r v (moments hp ha c a hr ht hi) he
    apply ((f true).sub (f false)).congr
    exact .of_forall fun x => by simp only [W,mul_sub,Pi.sub_apply]
  obtain ⟨j,B,b⟩ := product_bound_end hp c hr ht hi
  have m : Reg (fun x => damping e (-x) * W r v (source p c r t i) x) :=
    (show Continuous (fun x => damping e (-x)) by unfold damping;fun_prop).continuousOn.mul
      ((rightReg r v true (j true)).sub (rightReg r v false (j false)))
  have u := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_one_lt_zero.le : (-1:ℝ)≤0)).mp
    ((root_int (-1)).const_mul B)
  apply u.mono' ((m.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have k := neg_pos.mpr hx.2
  rw [show W r v (source p c r t i) x = Bulk.power (Δ v) x *
      product r (source p c r t i) x / (x:ℂ)^4 by simp only [W,product,Clock.rhs];ring,
    norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Span.contraction he.le k.le)).trans
  rw [norm_div,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos k,
    show (Δ v).re=3/2 by simp [Δ,ix],norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b x hx)
    (Real.rpow_nonneg k.le _)) (by positivity : 0≤(-x)^4)).trans
  have z : (-x)^(3/2:ℝ) * (-x)^2 / (-x)^4 = (-x)^(-1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add k,← Real.rpow_sub k]
    norm_num
  rw [← z]
  exact le_of_eq (by ring)

end MWZ.ExchangeCharged
