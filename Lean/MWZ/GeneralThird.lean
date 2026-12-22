module
public import MWZ.SelectionProof
public import MWZ.ExchangeSqueezedPathGeometry

/-! Selection on the actual route used by rawT and rawU. The hard
directions may keep rotating as the external soft momentum vanishes. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Spectrum MWZ.Selection

def Third (i j s : ℝ → Vec) : Prop :=
  ∀ t ∈ threeLedger, ∀ G ∈ (t.job 0).L.target, useGraph (t.job 0).both G = true →
    (t ∈ selected third threeLedger ↔
      SoftWire (fun q => External.route (i q) (j q) (s q)) t G)

variable {R : ℝ} {i j s : ℝ → Vec}

private lemma vanishing {Q : ℝ → Vec} (h : Tendsto (fun q => mag (Q q)) pos0 (𝓝 0)) :
    Tendsto Q pos0 (𝓝 0) := by
  apply squeeze_zero_norm' _ h
  filter_upwards with q
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro x
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sq]
  exact Finset.single_le_sum (f:=fun a => Q q a * Q q a)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ x)

private lemma hard_side (h : ExchangeSqueezed.Moving R i j s)
    (a : Fin (3-1)) {I : Labels} (v : I = [a.val] ∨ I = [a.val,3-1]) :
    Tendsto (fun q => mag (vector I (External.route (i q) (j q) (s q)))) pos0 (𝓝 R) := by
  rcases v with rfl | rfl
  · fin_cases a
    · simpa [External.route,vector] using h.scale
    · simpa [External.route,vector] using h.swap.scale
  · fin_cases a
    · apply h.swap.scale.congr'
      filter_upwards [h.close] with q z
      have e : i q + s q = - j q := eq_neg_of_add_eq_zero_left (by rwa [add_right_comm])
      simp [vector,External.route,e,mag_flip]
    · apply h.scale.congr'
      filter_upwards [h.close] with q z
      have e : j q + s q = - i q := eq_neg_of_add_eq_zero_left
        (by rw [add_comm _ (i q),← add_assoc,z])
      simp [vector,External.route,e,mag_flip]

theorem third_path (hR : 0<R) (h : ExchangeSqueezed.Moving R i j s) : Third i j s := by
  let K := fun q => External.route (i q) (j q) (s q)
  have closed : ∀ᶠ q in pos0, vector (List.range 3) (K q) = 0 := by
    filter_upwards [h.close] with q z
    rw [show List.range 3 = [0,1,2] by decide]
    simpa [vector,K,External.route,← add_assoc] using z
  intro t ht G g u
  constructor
  · intro sel
    obtain ⟨r,x,y,b,Q,wireQ,small⟩ := Selection.prove.tu.softLine t sel G g u
    have l : Bond.link r x y ∈ G := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes ((t.job 0).side r)) by rw [b]; simp)).1
    refine ⟨r,x,y,l,fun q => Q (K q),fun q => wireQ (K q),vanishing (small K closed ?_)⟩
    apply (show Tendsto (fun q : ℝ => q) pos0 (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [third,vector,K,External.route,h.radial q hq]
  · rintro ⟨r,x,y,l,Q,e,b⟩
    by_contra no
    rw [selected,List.mem_filter,and_iff_right ht] at no
    simp at no
    obtain ⟨w,_⟩ := wire t 0 G g u r x y l
    have hit := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes ((t.job 0).side r)) by rw [w]; simp)).2
    obtain ⟨a,touch⟩ := rigid3 t ht no G g u _ l hit
    obtain ⟨I,v,d⟩ : ∃ I : Labels, (I = [a.val] ∨ I = [a.val,3-1]) ∧
        touches I t.place ((t.job 0).side r) G := by
      rcases touch with left|right
      · exact ⟨_,.inl rfl,left⟩
      · exact ⟨_,.inr rfl,right⟩
    have big : Tendsto (fun q => mag (Q q)) pos0 (𝓝 R) := by
      apply (hard_side h a v).congr'
      filter_upwards [closed] with q c
      have z := (third_consistent t ht G g u).2
      have eq := Option.some.inj ((e q).symm.trans (wire t (K q) G g u r x y l).2)
      change mag (vector I (K q)) = mag (Q q)
      rw [eq]
      rcases flips d (K q) ((z.map _).sum_eq.trans c) with y|y <;> simp [y,mag_flip]
    have small : Tendsto (fun q => mag (Q q)) pos0 (𝓝 0) := by
      simpa [Function.comp_def,mag,scalar] using ExchangeBox.vector_cont.continuousAt.tendsto.comp b
    exact hR.ne (tendsto_nhds_unique small big)

end MWZ.General
