module
public import MWZ.LateTools
/-! Uniform light-leg estimates on any compact band of nonzero hard momenta. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

def Band (d D : ℝ) (k : Vec) := d ≤ mag k ∧ mag k ≤ D
lemma unit_bound (T : ℝ) (b : Bool) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (-T) 0,
    ‖(light 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)).f t - 1‖ ≤ A*t^2 := by
  let U := light 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)
  have j := light_jet 1 (Dyson.branchSign b) 1 (Dyson.branch_sq b)
  obtain ⟨C,hC,h⟩ := j.value.exists_pos
  obtain ⟨a,ha,v⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h.bound
  obtain ⟨B,H⟩ := isCompact_Icc (a := -T) (b := 0) |>.exists_bound_of_continuousOn
    (f := fun t => U.f t - 1) (j.cont.sub continuous_const).continuousOn
  refine ⟨C + |B|/a^2,by positivity,?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · subst t; simp [light,plane]
  rcases le_or_gt t a with z|z
  · apply (H _ ht).trans
    apply (le_abs_self B).trans
    have an := (mem_Iio.mp ha).ne
    have g : a^2 ≤ t^2 := by rw [← neg_sq a,← neg_sq t];exact pow_le_pow_left₀ (neg_nonneg.mpr (mem_Iio.mp ha).le) (neg_le_neg z) 2
    calc |B| = (|B|/a^2)*a^2 := by field_simp
         _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC.le) g (sq_nonneg _) (by positivity)
  · have f : ‖U.f t - 1‖ ≤ C * ‖t^2‖ := v (show t ∈ Ioo a 0 from ⟨z,e⟩)
    rw [Real.norm_of_nonneg (sq_nonneg _)] at f
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))

structure Legs (L d D C : ℝ) : Prop where
  pos : 0 ≤ C
  size : ∀ k, Band d D k → ∀ t ∈ Ico (-L) 0, ∀ a b, ‖external k a b t‖ ≤ C
  diff : ∀ k, Band d D k → ∀ t ∈ Ico (-L) 0,
    ‖external k false true t - external k false false t‖ ≤ C*r L t^8
  deriv : ∀ k, Band d D k → ∀ t ∈ Ico (-L) 0, ∀ b, ‖external k true b t‖ ≤ C*r L t^4

theorem legs (l : 0 < L) (hd : 0 < d) (hD : 0 < D) : ∃ C, Legs L d D C := by
  obtain ⟨A,hA,J⟩ := unit_bound (D*L) true
  obtain ⟨B,hB,K⟩ := unit_bound (D*L) false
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
      · exact (K _ z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (sq_nonneg _))
      · exact (J _ z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (sq_nonneg _))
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
  refine ⟨2*E+V+N,by positivity,?_,?_,?_⟩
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
