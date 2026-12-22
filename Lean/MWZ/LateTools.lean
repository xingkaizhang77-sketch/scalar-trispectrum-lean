module
public import MWZ.WindowApply
public import MWZ.OriginalVertex
import all Clock.BDModeWindow
/-! Keep the time powers in the soft-line error. The scale L is the
absolute value of the fixed early endpoint. The fourth root is just
a bookkeeping device for fractional exponents. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

def r (L t : ℝ) := ((-t)/L)^((1:ℝ)/4)
lemma rp (l : 0 < L) (h : x < 0) : 0 < r L x :=
  Real.rpow_pos_of_pos (div_pos (neg_pos.mpr h) l) _
lemma rm (l : 0 < L) (h : x ≤ y) (k : y < 0) : r L y ≤ r L x :=
  Real.rpow_le_rpow (div_nonneg (neg_nonneg.mpr k.le) l.le)
    (div_le_div_of_nonneg_right (neg_le_neg h) l.le) (by norm_num)
lemma ru (l : 0 < L) (h : x ∈ Ico (-L) 0) : r L x ≤ 1 :=
  Real.rpow_le_one (div_nonneg (neg_nonneg.mpr h.2.le) l.le)
    ((div_le_one l).mpr (by linarith [h.1])) (by norm_num)
lemma r4 (l : 0 < L) (h : x < 0) : -x = L * r L x ^ 4 := by
  unfold r
  rw [← Real.rpow_mul_natCast (div_nonneg (neg_nonneg.mpr h.le) l.le)]
  norm_num
  field_simp

lemma mode_weight (l : 0 < L) (h : x < 0) :
    ‖power (3/2) x‖ = L^((3:ℝ)/2)*r L x^6 := by
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr h)]
  norm_num
  rw [r4 l h,Real.mul_rpow l.le (by positivity)]
  have u := rp l h
  rw [← Real.rpow_natCast_mul u.le]
  norm_num

abbrev rline (u : Wave) (x y : ℝ) (a b : Bool) :=
  MWZ.line x y a b (heavy (u x) (u y))
def err (m s x y : ℝ) (a b : Bool) :=
  rline (mode s m) x y a b - rline (approxMode s m) x y a b
lemma laterL (u : Wave) (h : y < x) (a b : Bool) :
    rline u x y a b = rline u x y true b := by
  unfold rline
  rw [heavy_eq,heavy_eq]
  cases a <;> cases b <;> simp [propagator,h]
lemma laterR (u : Wave) (h : x ≤ y) (a b : Bool) :
    rline u x y a b = rline u x y a true := by
  unfold rline
  rw [heavy_eq,heavy_eq]
  cases a <;> cases b <;> simp [propagator,not_lt.mpr h]
lemma edgeNorm (u : Wave) (x y : ℝ) (a b : Bool) :
    ‖rline u x y a b‖ = ‖u x‖ * ‖u y‖ := by
  unfold rline
  rw [heavy_eq]
  cases a <;> cases b <;> cases decide (y < x) <;>
    simp [propagator]
lemma edgeSub (u v : Wave) (x y : ℝ) (a b : Bool) :
    ‖rline u x y a b - rline v x y a b‖ ≤
      ‖u x‖ * ‖u y - v y‖ + ‖u x - v x‖ * ‖v y‖ := by
  have e : ‖u x * conj (u y) - v x * conj (v y)‖ ≤
      ‖u x‖ * ‖u y - v y‖ + ‖u x - v x‖ * ‖v y‖ := by
    rw [show u x*conj (u y)-v x*conj (v y) =
      u x*conj (u y-v y)+(u x-v x)*conj (v y) by rw [map_sub];ring]
    exact (norm_add_le _ _).trans (by simp only [norm_mul,RCLike.norm_conj,le_refl])
  have f := e
  rw [← RCLike.norm_conj (u x * conj (u y) - v x * conj (v y)),map_sub,map_mul,map_mul,
    starRingEnd_self_apply,starRingEnd_self_apply] at f
  unfold rline
  rw [heavy_eq,heavy_eq]
  cases a <;> cases b <;> cases decide (y < x) <;>
    simp only [propagator,Bool.false_eq_true,↓reduceIte] <;> first | exact e | exact f

def Soft (L m s C : ℝ) := ∀ x ∈ Ico (-L) 0, ∀ y ∈ Ico (-L) 0, ∀ a b,
  ‖err m s x y a b‖ ≤ C*s^2*r L x^6*r L y^6*(r L x^8+r L y^8)

theorem soft (hm : m ≠ 0) (l : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), Soft L m s C := by
  obtain ⟨A,hA,hb⟩ := (quadratic_error hm).exists_pos
  obtain ⟨δ,hδ,b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb.bound
  obtain ⟨B,hB,H⟩ := global_bound hm
  let P := L^((3:ℝ)/2)
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨P^2*A*B*L^2,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mem_Ioi.mp hδ) l)] with k hk
  have each (t : ℝ) (h : t ∈ Ico (-L) 0) :
      ‖mode k m t‖ ≤ P*r L t^6*B ∧ ‖approxMode k m t‖ ≤ P*r L t^6*B ∧
      ‖mode k m t - approxMode k m t‖ ≤ P*r L t^6*(A*(k*(L*r L t^4))^2) := by
    have j := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk.1) h.2
    have z : -k*t < δ := by
      rw [neg_mul,← mul_neg]
      exact (mul_le_mul_of_nonneg_left (show -t ≤ L by linarith [h.1]) hk.1.le).trans_lt
        ((lt_div_iff₀ l).mp hk.2)
    have g : ‖outgoing m (-k*t)-leading m (-k*t)‖ ≤ A*‖(-k*t)^2‖ :=
      b (show -k*t ∈ Ioo 0 δ from ⟨j,z⟩)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at g
    rw [mode,approxMode,← mul_sub,norm_mul,norm_mul,norm_mul,mode_weight l h.2,← r4 l h.2,mul_neg,← neg_mul]
    exact ⟨mul_le_mul_of_nonneg_left (H _ j).1 (by positivity),
      mul_le_mul_of_nonneg_left (H _ j).2 (by positivity),mul_le_mul_of_nonneg_left g (by positivity)⟩
  intro x hx y hy a c
  have U := each x hx
  have V := each y hy
  apply (edgeSub (mode k m) (approxMode k m) x y a c).trans
  apply (add_le_add (mul_le_mul U.1 V.2.2 (norm_nonneg _) (by positivity))
    (mul_le_mul U.2.2 V.2.1 (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)
end MWZ.Window.Late
