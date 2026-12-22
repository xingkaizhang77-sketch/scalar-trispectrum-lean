module
public import MWZ.HardPairLimit
public import Clock.BDModeWindow
import all Clock.BDModeWindow

/-! An integrated, uniform estimate for the internal soft line on a common
finite window. Other lines and external data may vary with the soft
momentum. The L¹ norm of the remaining weight is displayed explicitly. -/
open Filter Set MeasureTheory Complex QFT.InIn Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window

variable {n : ℕ}

lemma line_bound {k A B : ℝ} {u v : Wave} (hb : 0 ≤ B)
    (a : Signs n) (t : Times n) (i j : Fin n) (h : ∀ r,
      ‖u (t r) - v (t r)‖ ≤ A*k^2 ∧ ‖u (t r)‖ ≤ B ∧ ‖v (t r)‖ ≤ B) :
    ‖Dline u a t i j - Dline v a t i j‖ ≤ (2*A*B)*k^2 := by
  have est (x y : Fin n) :
      ‖u (t x)*conj (u (t y)) - v (t x)*conj (v (t y))‖ ≤ (2*A*B)*k^2 := by
    obtain ⟨e,f,_⟩ := h x
    obtain ⟨g,_,l⟩ := h y
    rw [show u (t x)*conj (u (t y))-v (t x)*conj (v (t y)) =
      u (t x)*conj (u (t y)-v (t y))+(u (t x)-v (t x))*conj (v (t y)) by rw [map_sub];ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,RCLike.norm_conj]
    apply (add_le_add (mul_le_mul f g (norm_nonneg _) hb)
      (mul_le_mul e l (norm_nonneg _) ((norm_nonneg _).trans e))).trans
    exact le_of_eq (by ring)
  have r := est j i
  rw [mul_comm (u (t j)),mul_comm (v (t j))] at r
  unfold Dline
  rw [heavy_eq,heavy_eq]
  cases a i <;> cases a j <;> cases decide (t j < t i) <;>
    simp only [propagator, Bool.false_eq_true, ↓reduceIte] <;> first | exact est i j | exact r

lemma line_reg {w : Cutoffs} {u : Wave} (h : Reg u) (a : Signs n) (i j : Fin n) :
    ContinuousOn (fun t => Dline u a t i j) (box w n) :=
  ((Dyson.conformal w).line_continuous h (a i) (a j)).comp
    (show ContinuousOn (fun t : Times n => (t i,t j)) (box w n) from
      (continuous_apply i).continuousOn.prodMk (continuous_apply j).continuousOn)
    (fun _ (ht : _ ∈ box w n) => ⟨ht i (mem_univ _),ht j (mem_univ _)⟩)

def segment (w : Cutoffs) (F : Signs n → Times n → ℂ) (i j : Fin n) (u : Wave) :=
  sk (window w) (fun a t => F a t * Dline u a t i j)
def size (w : Cutoffs) (F : Signs n → Times n → ℂ) :=
  ∑ a : Signs n, ∫ t, ‖F a t‖ ∂base (window w) n

def Estimate (p : Model) (w : Cutoffs) (k C : ℝ) :=
  ∀ {n : ℕ} (F : Signs n → Times n → ℂ) (i j : Fin n),
    (∀ a, ContinuousOn (F a) (box w n)) →
    ‖segment w F i j (mode k p.m) - segment w F i j (approxMode k p.m)‖ ≤
      size w F * (C*k^2)

theorem estimate (p : Model) (w : Cutoffs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in 𝓝[>] (0:ℝ), Estimate p w k C := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,B,ha,hb,e⟩ := uniform_mode hm (neg_pos.mpr w.ha)
  refine ⟨2*A*B,by positivity,?_⟩
  filter_upwards [e,self_mem_nhdsWithin] with k h hk
  have hk' : 0 < k := hk
  have f : Reg (mode k p.m) :=
    fun _ ht => ((free hk' hm).d _ ht).continuousAt.continuousWithinAt
  have g := approx_cont p.m hk'
  intro n F i j r
  unfold segment sk size
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  have l := on_box ((r a).mul (line_reg f a i j))
  have o := on_box ((r a).mul (line_reg g a i j))
  change Integrable (fun t => F a t * Dline (mode k p.m) a t i j) _ at l
  change Integrable (fun t => F a t * Dline (approxMode k p.m) a t i j) _ at o
  rw [← integral_sub l o]
  refine (norm_integral_le_of_norm_le ((on_box (r a)).norm.mul_const (2*A*B*k^2)) ?_).trans ?_
  · filter_upwards [box_mem w] with t ht
    rw [← mul_sub,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply line_bound hb
    intro j
    apply h
    rw [neg_neg]
    exact ⟨(ht j (mem_univ _)).1,(Dyson.conformal w).negative _ (ht j (mem_univ _))⟩
  · rw [integral_mul_const]

end MWZ.Window
