module
public import MWZ.LateVertex
/-! Sum the outer mixing sign first. At the later end of the remaining soft
line, the contour propagator is independent of that end's branch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {C H U V : ℝ} {f g : EndPt}
structure Endpoint (z U : ℝ) (f : EndPt) : Prop where
  pos : 0 ≤ U
  bound : ∀ a, ‖f a‖ ≤ U
  cancel : ‖∑ a : Bool, f a‖ ≤ U*z^7

lemma Leaf.endpt (h : Leaf x U f) (hx : 0 ≤ x) (a : x ≤ 1) : Endpoint x U f :=
  ⟨h.pos,h.bound,h.cancel.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hx a (by decide)) h.pos)⟩
lemma boolnorm {A : ℝ} {v : EndPt} (h : ∀ a, ‖v a‖ ≤ A) :
    ‖∑ a : Bool, v a‖ ≤ 2*A := by
  rw [Fintype.sum_bool,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h _) (h _))

def Hard (L m H : ℝ) := ∀ k : ℝ, 0 < k → ∀ x ∈ Ico (-L) 0, ∀ y ∈ Ico (-L) 0, ∀ a b,
    ‖rline (mode k m) x y a b‖ ≤ H*r L x^6*r L y^6
lemma hard (hm : m ≠ 0) (l : 0 < L) : ∃ H, 0 ≤ H ∧ Hard L m H := by
  obtain ⟨B,hB,G⟩ := global_bound hm
  refine ⟨(L^((3:ℝ)/2)*B)^2,by positivity,?_⟩
  intro k hk x hx y hy a b
  rw [edgeNorm,mode,mode,norm_mul,norm_mul,mode_weight l hx.2,mode_weight l hy.2]
  have u := (G _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx.2)).1
  have v := (G _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy.2)).1
  apply (mul_le_mul (mul_le_mul_of_nonneg_left u (by positivity))
    (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

def half (m k x y : ℝ) (f g : EndPt) : EndPt :=
  fun a => f a * ∑ b, g b * rline (mode k m) x y a b

theorem half_bound (l : 0 < L) (h : Hard L m H) (hh : 0 ≤ H) {k : ℝ} (hk : 0 < k)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) (v : 0 ≤ V)
    (j : ∀ a, ‖f a‖ ≤ V*r L x^8) (w : Leaf (r L y) U g) :
    Endpoint (r L x) (4*V*U*H*r L y^13) (half m k x y f g) := by
  have u := w.pos
  have px := (rp l hx.2).le
  have py := (rp l hy.2).le
  have z (a : Bool) : ‖half m k x y f g a‖ ≤ 2*V*U*H*r L y^13*r L x^7 := by
    unfold half
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (j a) (norm_nonneg _)).trans
    rcases le_or_gt x y with e|e
    · simp_rw [laterR _ e a,← Finset.sum_mul]
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul w.cancel (h k hk x hx y hy a true) (norm_nonneg _) (by positivity)) (by positivity)).trans
      have cy : r L y^14 ≤ r L y^13 := pow_le_pow_of_le_one py (ru l hy) (by decide)
      have cx : r L x^14 ≤ r L x^7 := pow_le_pow_of_le_one px (ru l hx) (by decide)
      calc
        _ = 1*V*U*H*r L y^14*r L x^14 := by ring
        _ ≤ _ := by gcongr; norm_num
    · have k' (b : Bool) : ‖g b*rline (mode k m) x y a b‖ ≤ U*(H*r L x^6*r L y^6) := by
        rw [norm_mul]
        exact mul_le_mul (w.bound b) (h k hk x hx y hy a b) (norm_nonneg _) u
      apply (mul_le_mul_of_nonneg_left (boolnorm k') (by positivity)).trans
      calc
        _ = 2*V*U*H*r L y^6*r L x^7*r L x^7 := by ring
        _ ≤ 2*V*U*H*r L y^6*r L y^7*r L x^7 := by gcongr;exact rm l e.le hx.2
        _ = _ := by ring
  refine ⟨by positivity,fun a => (z a).trans ?_,(boolnorm z).trans (le_of_eq (by ring))⟩
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ px (ru l hx))).trans (by gcongr;norm_num)

def joinSK (m s x y : ℝ) (f g : EndPt) := ∑ a, ∑ b, f a*g b*err m s x y a b

theorem join_bound (l : 0 < L) (h : Soft L m s C) (hc : 0 ≤ C)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0)
    (j : Endpoint (r L x) U f) (w : Endpoint (r L y) V g) :
    ‖joinSK m s x y f g‖ ≤ 4*U*V*C*s^2*r L x^13*r L y^13 := by
  have u := j.pos
  have v := w.pos
  have px := (rp l hx.2).le
  have py := (rp l hy.2).le
  unfold joinSK
  rcases le_or_gt x y with e|e
  · have i (a b : Bool) : err m s x y a b = err m s x y a true := by
      unfold err;rw [laterR _ e a b,laterR _ e a b]
    simp_rw [i,← Finset.sum_mul,← Finset.mul_sum]
    have z (a : Bool) :
        ‖f a * (∑ b, g b) * err m s x y a true‖ ≤
          U*(V*r L y^7)*(C*s^2*r L x^6*r L y^6*(r L x^7+r L x^7)) := by
      rw [norm_mul,norm_mul]
      refine mul_le_mul (mul_le_mul (j.bound _) w.cancel (norm_nonneg _) u) ?_ (norm_nonneg _) (by positivity)
      apply (h _ hx _ hy _ _).trans
      have z' : r L x^8 ≤ r L x^7 := pow_le_pow_of_le_one px (ru l hx) (by decide)
      exact mul_le_mul_of_nonneg_left (add_le_add z'
        ((pow_le_pow_left₀ py (rm l e hy.2) 8).trans z')) (by positivity)
    exact (boolnorm z).trans (le_of_eq (by ring))
  · have i (a b : Bool) : err m s x y a b = err m s x y true b := by
      unfold err;rw [laterL _ e a b,laterL _ e a b]
    rw [Finset.sum_comm]
    simp_rw [i,← Finset.sum_mul]
    have z (b : Bool) :
        ‖(∑ a, f a) * g b * err m s x y true b‖ ≤
          U*r L x^7*V*(C*s^2*r L x^6*r L y^6*(r L y^7+r L y^7)) := by
      rw [norm_mul,norm_mul]
      refine mul_le_mul (mul_le_mul j.cancel (w.bound _) (norm_nonneg _) (by positivity)) ?_
        (norm_nonneg _) (by positivity)
      apply (h _ hx _ hy _ _).trans
      have z' : r L y^8 ≤ r L y^7 := pow_le_pow_of_le_one py (ru l hy) (by decide)
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((pow_le_pow_left₀ px (rm l e.le hx.2) 8).trans z') z') (by positivity)
    exact (boolnorm z).trans (le_of_eq (by ring))
end MWZ.Window.Late
