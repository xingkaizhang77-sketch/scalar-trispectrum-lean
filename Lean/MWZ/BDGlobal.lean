module
public import MWZ.BridgeSum
public import MWZ.OriginalVertex
import all Clock.BDModeWindow
/-! Bounds uniform for all positive s and all past cutoffs L. The Taylor
estimate is local. Outside the Taylor domain we use the two global
bounds, without extending the asymptotic series term by term. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}


theorem global_quad (hm : m ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x →
      ‖outgoing m x-leading m x‖ ≤ A*x^2 := by
  obtain ⟨C,hC,hb⟩ := (quadratic_error hm).exists_pos
  obtain ⟨δ,hδ,b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb.bound
  obtain ⟨B,hB,H⟩ := global_bound hm
  have hz := mem_Ioi.mp hδ
  refine ⟨C + 2*B/δ^2,by positivity,?_⟩
  intro x hx
  rcases lt_or_ge x δ with h|h
  · have j : ‖outgoing m x-leading m x‖ ≤ C*‖x^2‖ := b (show x ∈ Ioo 0 δ from ⟨hx,h⟩)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at j
    exact j.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (H _ hx).1 (H _ hx).2).trans
    calc B+B = 2*B/δ^2*δ^2 := by field_simp;ring
         _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC.le) (by gcongr) (sq_nonneg _) (by positivity)

def GlobalModes (m A B : ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → ‖outgoing m x-leading m x‖ ≤ A*x^2) ∧
  (∀ x : ℝ, 0 < x → ‖outgoing m x‖ ≤ B ∧ ‖leading m x‖ ≤ B)
theorem all_soft {A B : ℝ} (h : GlobalModes m A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (l : 0 < L) {k : ℝ} (hk : 0 < k) :
    Soft L m k (L^3*A*B*L^2) := by
  let P := L^((3:ℝ)/2)
  have hp : 0 ≤ P := by unfold P; positivity
  have H := h.2
  have G := h.1
  rw [show L^3=P^2 by unfold P; rw [← Real.rpow_mul_natCast l.le];norm_num]
  have each (t : ℝ) (h : t ∈ Ico (-L) 0) :
      ‖mode k m t‖ ≤ P*r L t^6*B ∧ ‖approxMode k m t‖ ≤ P*r L t^6*B ∧
      ‖mode k m t - approxMode k m t‖ ≤ P*r L t^6*(A*(k*(L*r L t^4))^2) := by
    have j := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) h.2
    have g := G _ j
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

lemma all_hard {A B : ℝ} (h : GlobalModes m A B) (hB : 0 ≤ B) (l : 0 < L) :
    Hard L m (L^3*B^2) := by
  have G := h.2
  rw [show L^3*B^2=(L^((3:ℝ)/2)*B)^2 by
    rw [mul_pow,← Real.rpow_mul_natCast l.le];norm_num]
  intro k hk x hx y hy a b
  rw [edgeNorm,mode,mode,norm_mul,norm_mul,mode_weight l hx.2,mode_weight l hy.2]
  have u := (G _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hx.2)).1
  have v := (G _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hy.2)).1
  apply (mul_le_mul (mul_le_mul_of_nonneg_left u (by positivity))
    (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)


def JetBound (b : Bool) (A : ℝ) : Prop := ∀ t : ℝ, t ≤ 0 →
  ‖(light 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)).f t - 1‖ ≤ A*t^2
lemma all_unit (b : Bool) : ∃ A : ℝ, 0 ≤ A ∧ JetBound b A := by
  obtain ⟨A,hA,h⟩ := unit_bound 1 b
  refine ⟨A+3,by positivity,?_⟩
  intro t ht
  rcases le_total (-1) t with u|u
  · exact (h t ⟨u,ht⟩).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num)) (sq_nonneg _))
  apply (norm_sub_le _ _).trans
  simp only [light,plane,norm_mul,norm_exp,norm_one,one_mul]
  have e : (-I * ((1:ℝ):ℂ) * Dyson.branchSign b * t).re = 0 := by
    cases b <;> simp [Dyson.branchSign]
  rw [e,Real.exp_zero,mul_one]
  apply (add_le_add_left (norm_add_le _ _) _).trans
  have a : ‖Dyson.branchSign b‖ = 1 := by cases b <;> simp [Dyson.branchSign]
  simp only [norm_mul,ofReal_one,norm_one,norm_I,a,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonpos ht]
  nlinarith [mul_nonneg hA (sq_nonneg t)]

def legCost (d D A B L : ℝ) :=
  2*(1/(2*d^3)*(A+B)*D^2*L^2) + D^2*L*(1/(2*d^3)) + 1/(2*d^3)

theorem all_legs {A B : ℝ} (hA : 0 ≤ A) (J : JetBound true A)
    (hB : 0 ≤ B) (K : JetBound false B)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) : Legs L d D (legCost d D A B L) := by
  let N := 1/(2*d^3)
  have hn : 0 < N := by unfold N;positivity
  let E := N*(A+B)*D^2*L^2
  let V := D^2*L*N
  have he : 0 ≤ E := by unfold E; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have nn (p : ℝ) (hp : d ≤ p) : ‖extNorm p‖ ≤ N := by
    have pp := hd.trans_le hp
    unfold extNorm N
    rw [norm_div,norm_one,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg pp.le]
    norm_num
    gcongr
  have val (k : Vec) (h : Band d D k) (t : ℝ) (ht : t ∈ Ico (-L) 0) (b : Bool) :
      ‖external k false b t - extNorm (mag k)‖ ≤ E * r L t^8 := by
    have pp := hd.trans_le h.1
    have z : mag k * t ∈ Icc (-(D*L)) 0 :=
      ⟨by rw [← neg_le_neg_iff,neg_neg,← mul_neg]
          exact mul_le_mul h.2 (by linarith [ht.1]) (neg_nonneg.mpr ht.2.le) hD.le,
        mul_nonpos_of_nonneg_of_nonpos pp.le ht.2.le⟩
    have H : ‖(light 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)).f (mag k*t) - 1‖ ≤
        (A+B)*(mag k*t)^2 := by
      cases b
      · exact (K _ z.2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (sq_nonneg _))
      · exact (J _ z.2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (sq_nonneg _))
    have w : external k false b t - extNorm (mag k) = extNorm (mag k) *
        ((light 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)).f (mag k*t) - 1) := by
      change Light.external (fun _ => mag k) t 0 b - _ = _
      rw [Dyson.external_eq _ (i := 0) pp]
      simp only [Dyson.leg,Clock.Bulk.external,light,plane,ofReal_one,ofReal_mul]
      ring_nf
    rw [w,norm_mul]
    apply (mul_le_mul (nn _ h.1) H (norm_nonneg _) hn.le).trans
    rw [mul_pow,← neg_sq t,r4 l ht.2]
    calc
      _ ≤ N*((A+B)*(D^2*(L*r L t^4)^2)) := by gcongr; exact h.2
      _ = _ := by unfold E;ring
  have slope (k : Vec) (h : Band d D k) (t : ℝ) (ht : t ∈ Ico (-L) 0) (b : Bool) :
      ‖external k true b t‖ ≤ V * r L t^4 := by
    have pp := hd.trans_le h.1
    change ‖Light.slope (fun _ => mag k) t 0 b‖ ≤ _
    rw [Dyson.slope_eq _ (i := 0) pp b ht.2]
    simp only [Dyson.leg,Clock.Bulk.external,light,plane,norm_mul,norm_exp,norm_pow,norm_real,
      Real.norm_of_nonneg pp.le,Real.norm_eq_abs,abs_of_neg ht.2]
    have g : (-I * (mag k:ℂ) * Dyson.branchSign b * t).re = 0 := by
      cases b <;> simp [Dyson.branchSign]
    rw [g,Real.exp_zero,mul_one,r4 l ht.2]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pp.le h.2 2) (by positivity))
      (nn _ h.1) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by unfold V;ring)
  change Legs L d D (2*E+V+N)
  refine ⟨by positivity,?_,?_,?_⟩
  · intro k h t ht a b
    cases a
    · apply (norm_le_norm_sub_add _ (extNorm (mag k))).trans
      have j := (val k h t ht b).trans (mul_le_of_le_one_right he
        (pow_le_one₀ (rp l ht.2).le (ru l ht)))
      exact (add_le_add j (nn _ h.1)).trans (by linarith)
    · exact ((slope k h t ht b).trans (mul_le_of_le_one_right hv
        (pow_le_one₀ (rp l ht.2).le (ru l ht)))).trans (by linarith)
  · intro k h t ht
    apply (norm_sub_le_norm_sub_add_norm_sub _ (extNorm (mag k)) _).trans
    rw [norm_sub_rev (extNorm _)]
    apply (add_le_add (val k h t ht true) (val k h t ht false)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro k h t ht b
    exact (slope k h t ht b).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end MWZ.Window.Late
