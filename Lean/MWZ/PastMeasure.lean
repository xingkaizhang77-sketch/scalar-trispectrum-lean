module
public import MWZ.PastTriangle
/-! The conformal density is put back inside each of the ordered
integrals before applying the large-time bounds. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Spectrum MWZ.Tilt

def jac (t : ℝ) : ℂ := ((t:ℂ)^4)⁻¹
def wedge (b : Bool) : Set (Times 2) :=
  if b then {y | max (-y 1) 1 < -y 0} else {y | max (-y 0) 1 < -y 1}
def pair (b : Bool) (t z : ℝ) : Times 2 :=
  if b then ![-t,-z] else ![-z,-t]

lemma wedge_meas (b : Bool) : MeasurableSet (wedge b) := by
  cases b <;> simp only [wedge,ite_true,Bool.false_eq_true,ite_false] <;>
    apply measurableSet_lt <;> fun_prop

lemma density (f : Wave) :
    (∫ x, f x ∂allTime) = ∫ t in Ioi (0:ℝ), jac t * f (-t) := by
  rw [allTime,Tilt.line,restrict_withDensity measurableSet_Iio,
    integral_withDensity_eq_integral_toReal_smul (by unfold Dyson.scale;fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_Iic_eq_integral_Iio,
    show Ioi (0:ℝ) = Ioi (-0:ℝ) by rw [neg_zero],
    ← integral_comp_neg_Iic 0 (fun t : ℝ => jac t * f (-t))]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [neg_neg,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp [jac,Dyson.scale,div_eq_mul_inv]
  exact .inl (by rw [← inv_neg,inv_pow])
lemma integral_two (b : Bool) {F : Times 2 → ℂ} (h : Integrable F (Window.base allTime 2)) :
    (∫ y, F y ∂Window.base allTime 2) =
      ∫ z, ∫ t, F (if b then ![t,z] else ![z,t]) ∂allTime ∂allTime := by
  let f : ℝ × ℝ → ℂ := fun u => F ![u.1,u.2]
  have v := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => allTime)
  have a : f ∘ MeasurableEquiv.piFinTwo (fun _ => ℝ) = F := by
    funext y
    change F ![y 0,y 1] = F y
    congr 1
    funext i
    fin_cases i <;> rfl
  have g : Integrable f (allTime.prod allTime) := (v.integrable_comp_emb (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp
    (by rw [a];exact h)
  have z := v.integral_comp' f
  change (∫ y, (f ∘ MeasurableEquiv.piFinTwo (fun _ => ℝ)) y ∂Window.base allTime 2) = _ at z
  rw [a] at z
  cases b
  · exact z.trans (integral_prod f g)
  · exact z.trans (integral_prod_symm f g)

lemma ordered (b : Bool) {F : Times 2 → ℂ} (h : Integrable F (Window.base allTime 2)) :
    (∫ y in wedge b, F y ∂Window.base allTime 2) =
    ∫ z in Ioi (0:ℝ), ∫ t in Ioi (max z 1), jac t * jac z * F (pair b t z) := by
  rw [← integral_indicator (wedge_meas b),integral_two b (h.indicator (wedge_meas b)),density]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  have d : Ioi (max z 1) ⊆ Ioi 0 := Ioi_subset_Ioi (le_trans zero_le_one (le_max_right _ _))
  rw [density,← integral_const_mul,← inter_eq_right.mpr d,← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  cases b <;> simp [indicator,wedge,pair] <;> split <;> ring
end MWZ.Past
