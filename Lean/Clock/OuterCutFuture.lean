module
public import Clock.RoutedSK
/-! Outside the source interval, the two branches have common homogeneous
data. The endpoint functional tends to zero for all such data. -/
open Complex Filter Set Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.OuterCut
open InIn

variable {r m : ℝ} (D : Kernel r (Δ m)) (A B : ℂ)

def boundary (x : ℝ) :=
  let F := fun y => D.u y*A + D.v y*B
  let dF := fun y => D.du y*A + D.dv y*B
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  flux (Δ m) (power (Δ m)) U.f U.v F dF x -
    flux (Δ m) (power (Δ m)) V.f V.v F dF x

private lemma control {f : Wave} (h : Controlled (-1) f) : bounded f := by
  obtain ⟨K,hK,h⟩ := h
  refine BoundedSource.bound (a := -1) ⟨K,hK,?_⟩ (by norm_num)
  intro x hx h0
  apply (h x hx h0).trans
  apply mul_le_of_le_one_right hK
  exact Real.sqrt_le_one.mpr (pow_le_one₀ (neg_pos.mpr h0).le (by linarith))

theorem boundary_zero (hm : m ≠ 0) :
    Tendsto (boundary D A B) future (𝓝 0) := by
  obtain ⟨hu,hdu⟩ := free_control D.hu hm (-1)
  obtain ⟨hv,hdv⟩ := free_control D.hv hm (-1)
  have F := ((control hu).const_mul_left A).add ((control hv).const_mul_left B)
  have dF := ((control hdu).const_mul_left A).add ((control hdv).const_mul_left B)
  have u := light_jet r (-1) (extNorm r) (by norm_num)
  have v := light_jet r 1 (extNorm r) (by norm_num)
  have d := u.value.sub v.value
  have e := u.slope.sub v.slope
  have h := (bounded.times F ((d.const_mul_left (Δ m)).add e)).sub (bounded.times dF d)
  apply (quad.decay h m).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nx := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  simp only [boundary,flux,external,logDeriv]
  field_simp
  ring

end Clock.Bulk.SK.OuterCut
