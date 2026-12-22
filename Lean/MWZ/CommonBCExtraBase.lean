module
public import MWZ.CommonBCShared
public import MWZ.BDOrderBCContour
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.BDOrderBC
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

lemma branchExtra (p : Model) (ht : 0<t) (hi : 0<mag i) (d b : Bool) :
    Admits b (-t) (extra p t i d b) := by
  by_cases h : b=d
  · have j : Admits (!b) 0 (rightMode p (!b) (mag i)) := ⟨_,small_mode p (!b) hi⟩
    apply ((light_v b ht).tneg.rmul (j.scale (External.pref p)).flip).congr
    intro y _
    simp [extra,h]
  apply ((light_f b ht).scale 0).congr
  intro y _
  simp [extra,h]

lemma vel_norm (b : Bool) (t : ℝ) (hx : x<0) :
    ‖vel (Dyson.leg t b).v x‖ = (-x)^2 * (|t|^2 * ‖extNorm t‖) := by
  cases b <;> simp [vel,Dyson.leg,Bulk.external,Bulk.light,plane,Dyson.branchSign,
    norm_exp,abs_of_neg hx] <;> ring

variable {U F : Wave}
lemma linearExtra (p : Model) (ht : 0<t) (hi : 0<mag i) (d b : Bool)
    (u : Reg U) {M : ℝ} (m : 0≤M) (z : ∀ x : ℝ, x<0 → ‖U x‖ ≤ M*(-x)^(3/2:ℝ)) :
    ∃ C : ℝ, 0≤C ∧ Reg (density U (extra p t i d b)) ∧
      ∀ x : ℝ, x<0 → ‖density U (extra p t i d b) x‖ ≤ C*(-x) := by
  obtain ⟨N,n,r⟩ := field_bound p
  obtain ⟨_,g⟩ := branchExtra p ht hi d b
  refine ⟨M * (|t|^2 * ‖extNorm t‖) * (‖External.pref p‖*N),by positivity,?_,?_⟩
  · exact (u.mul g.reg).div (continuous_ofReal.pow _).continuousOn
      (fun _ h => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp h).ne))
  intro x hx
  have h := neg_pos.mpr hx
  rw [density,extra]
  split
  · rw [norm_div,norm_mul,norm_mul,vel_norm b t hx,RCLike.norm_conj,norm_mul,
      norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx]
    apply (div_le_div_of_nonneg_right (mul_le_mul (z x hx) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (r (!b) _ hi x hx).2 (norm_nonneg _)) (by positivity))
        (by positivity) (by positivity)) (by positivity)).trans_eq
    have l : (-x)^(3/2:ℝ) * (-x)^(3/2:ℝ) = (-x)^3 := by
      rw [←Real.rpow_add h]; norm_num
    apply (div_eq_iff (by positivity)).mpr
    linear_combination (M*|t|^2*‖extNorm t‖*‖External.pref p‖*N*(-x)^2)*l
  rw [mul_zero,zero_div,norm_zero]
  positivity

def Nice (W : Wave) := (∃ C : ℝ, 0≤C ∧ Reg W ∧ ∀ x : ℝ, x<0 → ‖W x‖ ≤ C*(-x))

lemma Nice.late (u : Nice U) (_hx : x<0) : IntegrableOn U (Ioc x 0) := by
  obtain ⟨C,_,r,b⟩ := u
  have h : IntegrableOn (fun y : ℝ => C*(-y)) (Icc x 0) := (show Continuous (fun y : ℝ => C*(-y)) by fun_prop).continuousOn
    (s:=Icc x 0) |>.integrableOn_compact isCompact_Icc
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  apply (h.mono_set Ioo_subset_Icc_self).mono'
  · exact (r.mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using b y hy.2

lemma Nice.past (u : Nice U) (hx : x<0) (e : ℝ) (he : 0<e) :
    IntegrableOn (fun y => damping e |y| * U y) (Iic x) := by
  have c := weighted_int (u.late neg_one_lt_zero) he
  obtain ⟨C,m,r,b⟩ := u
  have d : ExchangeAbel.Growth U 1 C := ⟨r,m,fun y hy => by simpa using b y (hy.trans_lt neg_one_lt_zero)⟩
  have he' : 0<(e:ℂ).re := he
  have j := (d.integrable 4 0 he').sub ((d.integrable 5 0 he').const_mul (e:ℂ))
  have h : IntegrableOn (fun y => damping e |y| * U y) (Iic (-1:ℝ)) := by
    apply j.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have z := (mem_Iic.mp hy).trans_lt neg_one_lt_zero
    simp only [Pi.sub_apply,ExchangeAbel.entry,ExchangeAbel.pw,Bulk.power,damping,abs_of_neg z,
      ofReal_neg,neg_mul_neg,cpow_zero]
    field_simp [ofReal_ne_zero.mpr z.ne]
    ring
  exact (h.union c).mono_set (by rw [Iic_union_Ioc_eq_Iic neg_one_lt_zero.le]; exact Iic_subset_Iic.mpr hx.le)
end MWZ.CommonBC
