module
public import MWZ.PhaseChannel
/-! Continuity of hard propagators in the crossed channels, including
the same-branch ordering seam, on compact negative time windows. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window
variable {n : ℕ} {S : Set ℝ} {w : Cutoffs}

lemma averaged (F : ℝ → Signs n → Times n → ℂ) (c : IsCompact S)
    (h : ∀ a, ContinuousOn (fun z : ℝ × Times n => F z.1 a z.2) (S ×ˢ box w n)) :
    ContinuousOn (fun x => Window.sk (window w) (F x)) S := by
  apply continuousOn_finsetSum
  intro a _
  have b : IsCompact (box w n) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C,g⟩ := (c.prod b).exists_bound_of_continuousOn (h a)
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro x hx
    exact (on_box (w:=w) ((h a).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx,ht⟩))).aestronglyMeasurable
  · intro x hx
    exact (box_mem w).mono fun t ht => g (x,t) ⟨hx,ht⟩
  · exact integrable_const _
  · filter_upwards [box_mem w] with t ht
    exact (h a).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,ht⟩)

lemma normC {k : ℝ → Vec} (h : ContinuousOn k S) :
    ContinuousOn (fun t => mag (k t)) S := by
  apply ContinuousOn.sqrt
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).comp_continuousOn h).mul ((continuous_apply i).comp_continuousOn h)

lemma modes (p : Model) {k : ℝ → Vec} (h : ContinuousOn k S)
    (v : ∀ t ∈ S, 0 < mag (k t)) (i : Fin n) :
    ContinuousOn (fun z : ℝ × Times n => mode (mag (k z.1)) p.m (z.2 i)) (S ×ˢ box w n) := by
  have t : Continuous (fun z : ℝ × Times n => z.2 i) := (continuous_apply _).comp continuous_snd
  have neg (z : ℝ × Times n) (hz : z ∈ S ×ˢ box w n) : z.2 i < 0 :=
    (Dyson.conformal w).negative _ (hz.2 i (mem_univ _))
  have hm : 0 < p.m := Action.mu_pos p.principal
  have a : ContinuousOn (Bulk.power (3/2)) (Iio 0) :=
    fun x hx => (Bulk.power_deriv _ _ hx).continuousAt.continuousWithinAt
  have b : ContinuousOn (outgoing p.m) (Ioi 0) :=
    continuousOn_const.mul (show ContinuousOn (fun x => continuation p.m (edge x)) (Ioi 0) from
      fun x hx => (edge_equation p.m hm.ne' hx).1.continuousAt.continuousWithinAt)
  have u : ContinuousOn (fun z : ℝ × Times n => mag (k z.1)) (S ×ˢ box w n) :=
    (normC h).comp continuous_fst.continuousOn (fun _ h => h.1)
  exact (a.comp t.continuousOn neg).mul (b.comp (u.neg.mul t.continuousOn)
    (fun z hz => mul_pos_of_neg_of_neg (neg_lt_zero.mpr (v _ hz.1)) (neg z hz)))

lemma propagating (p : Model) {k : ℝ → Vec} (h : ContinuousOn k S)
    (v : ∀ t ∈ S, 0 < mag (k t)) (a : Signs n) (i j : Fin n) :
    ContinuousOn (fun z : ℝ × Times n => prop p (k z.1) a z.2 i j) (S ×ˢ box w n) := by
  let H (z : ℝ × Times n) := mode (mag (k z.1)) p.m
  have t (l : Fin n) : Continuous (fun z : ℝ × Times n => z.2 l) :=
    (continuous_apply _).comp continuous_snd
  have hg := (modes (w:=w) p h v i).mul (modes p h v j).star
  have hl := (modes (w:=w) p h v i).star.mul (modes p h v j)
  have he (z : ℝ × Times n) (hz : z ∈ (S ×ˢ box w n) ∩
      frontier {z : ℝ × Times n | z.2 j < z.2 i}) :
      H z (z.2 i) * conj (H z (z.2 j)) = conj (H z (z.2 i)) * H z (z.2 j) := by
    have eq : z.2 j = z.2 i := frontier_lt_subset_eq (t j) (t i) hz.2
    rw [eq,mul_comm]
  unfold prop Dline
  cases a i <;> cases a j <;> simp only [heavy_eq,propagator,decide_eq_true_eq]
  · exact ContinuousOn.if (fun z hz => (he z hz).symm) (hl.mono inter_subset_left)
      (hg.mono inter_subset_left)
  · exact hg
  · exact hl
  · exact ContinuousOn.if he (hg.mono inter_subset_left) (hl.mono inter_subset_left)
end MWZ.Probe
