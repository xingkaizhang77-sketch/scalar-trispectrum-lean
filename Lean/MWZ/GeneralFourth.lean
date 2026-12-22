module
public import MWZ.GeneralBPath
public import MWZ.SelectionProof

/-! Select the fourth external leg directly in the original frame.
No limiting vector, common axis or continuity of momentum paths is required. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.Spectrum MWZ.Selection MWZ.General

def Fourth (X : ℝ → Mom) (s : ℝ → Vec) : Prop :=
  ∀ t ∈ Link.full, ∀ G ∈ (t.job 0).L.target, useGraph (t.job 0).both G = true →
    (t ∈ selected Selection.fourth Link.full ↔
      SoftWire (fun q => withSoft (keep X q) (s q)) t G)

variable {D : Central.Data} {X : ℝ → Mom} {s : ℝ → Vec}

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

private lemma hard_side (h : Path D X s)
    (a : Fin (4-1)) {I : Labels} (v : I = [a.val] ∨ I = [a.val,4-1]) :
    ∃ R : ℝ, 0<R ∧
    Tendsto (fun q => mag (vector I (withSoft (keep X q) (s q)))) pos0 (𝓝 R) := by
  obtain ⟨rx,ry,rz,_⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  obtain ⟨R,hR,u⟩ : ∃ R : ℝ, 0<R ∧ Tendsto (fun q => mag (X q a.val)) pos0 (𝓝 R) := by
    fin_cases a
    · exact ⟨_,ry,h.first⟩
    · exact ⟨_,rz,h.second⟩
    · exact ⟨_,rx,h.third⟩
  have ha : a.val < 3 := a.isLt
  refine ⟨R,hR,?_⟩
  rcases v with rfl | rfl
  · simpa [withSoft,keep,ha,ha.ne,vector] using u
  · have small : Tendsto (fun q => mag (X q a.val + s q) - mag (X q a.val)) pos0 (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun q : ℝ => q) pos0 (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [h.soft] with q e
      have g := soft_gap (X q a.val + s q) (-(X q a.val))
      rw [mag_flip,show X q a.val + s q + -X q a.val = s q by abel,e] at g
      rwa [Real.norm_eq_abs]
    simpa [withSoft,keep,ha,ha.ne,vector] using small.add u

theorem Path.fourth_path (h : Path D X s) : Fourth X s := by
  let K := fun q => withSoft (keep X q) (s q)
  have closed : ∀ᶠ q in pos0, vector (List.range 4) (K q) = 0 := by
    filter_upwards [h.conserved] with q z
    rw [show List.range 4 = [0,1,2,3] by decide]
    simpa [vector,K,withSoft,keep,← add_assoc] using z
  intro t ht G g u
  constructor
  · intro sel
    obtain ⟨r,x,y,b,Q,wireQ,small⟩ := Selection.prove.bc.softLine t sel G g u
    have l : Bond.link r x y ∈ G := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes ((t.job 0).side r)) by rw [b]; simp)).1
    refine ⟨r,x,y,l,fun q => Q (K q),fun q => wireQ (K q),vanishing (small K closed ?_)⟩
    apply (show Tendsto (fun q : ℝ => q) pos0 (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [h.soft] with q hq
    simp [Selection.fourth,vector,K,withSoft,hq]
  · rintro ⟨r,x,y,l,Q,e,b⟩
    by_contra no
    rw [selected,List.mem_filter,and_iff_right ht] at no
    simp at no
    obtain ⟨w,_⟩ := wire t 0 G g u r x y l
    have hit := (List.mem_filter.mp
      (show Bond.link r x y ∈ G.filter (passes ((t.job 0).side r)) by rw [w]; simp)).2
    obtain ⟨a,touch⟩ := rigid4 t ht no G g u _ l hit
    obtain ⟨I,v,d⟩ : ∃ I : Labels, (I = [a.val] ∨ I = [a.val,4-1]) ∧
        touches I t.place ((t.job 0).side r) G := by
      rcases touch with left|right
      · exact ⟨_,.inl rfl,left⟩
      · exact ⟨_,.inr rfl,right⟩
    obtain ⟨R,hR,uR⟩ := hard_side h a v
    have big : Tendsto (fun q => mag (Q q)) pos0 (𝓝 R) := by
      apply uR.congr'
      filter_upwards [closed] with q c
      have z := (fourth_consistent t ht G g u).2
      have eq := Option.some.inj ((e q).symm.trans (wire t (K q) G g u r x y l).2)
      change mag (vector I (K q)) = mag (Q q)
      rw [eq]
      rcases flips d (K q) ((z.map _).sum_eq.trans c) with y|y <;> simp [y,mag_flip]
    have small : Tendsto (fun q => mag (Q q)) pos0 (𝓝 0) := by
      simpa [Function.comp_def,mag,scalar] using ExchangeBox.vector_cont.continuousAt.tendsto.comp b
    exact hR.ne (tendsto_nhds_unique small big)

end MWZ.GeneralB

