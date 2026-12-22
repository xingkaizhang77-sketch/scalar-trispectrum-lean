module
public import MWZ.RayGraphs
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Zero switches are permitted. Connect a fixed inclination to an arbitrarily narrow regulated ray. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Window.Split
variable (w : Cutoffs) {θ φ : ℝ} (p : Model) {k : Mom} {s e δ : ℝ}
    (hm : p.m≠0) (hs : 0<s) (hk : Fits k s)

lemma Allowed.diagonal (h : Allowed θ φ) : Allowed θ θ :=
  ⟨h.pos,h.small,h.sector,by linarith [h.pos],le_rfl⟩

lemma Allowed.next (h : Allowed θ φ) : Allowed φ φ := by
  have u : 0<φ := by linarith [h.pos,h.lower]
  exact ⟨u,h.upper.trans h.small,h.upper.trans_lt h.sector,by linarith,le_rfl⟩

include hm hs hk
theorem limit (h : Allowed θ θ) (he : 0≤e) (hd : 0≤δ) :
    Tendsto (fun x => LogPlane.channel (ray (clip w x) θ) p k s e δ collapsed) atBot
      (𝓝 (Sector.sum w θ p k s e δ collapsed)) := by
  simpa only [diag] using all_terms w h p hm hs hk he hd (S:=collapsed) (fun _ i => i)

theorem slide (h : Allowed θ φ) (he : 0≤e) (hd : 0≤δ) :
    Sector.sum w θ p k s e δ collapsed = Sector.sum w φ p k s e δ collapsed := by
  have l := all_terms w h p hm hs hk he hd (S:=collapsed) (fun _ i => i)
  refine tendsto_nhds_unique (l.congr' ?_) (limit w p hm hs hk h.next he hd)
  filter_upwards with x
  exact deform_channel _ p k s e δ (min_le_right _ _) _ (same (clip w x) θ φ) collapsed

theorem real (h : Allowed θ θ) (he : 0<e) (hd : 0≤δ) :
    Sector.sum w θ p k s e δ collapsed = Sector.sum w 0 p k s e δ collapsed := by
  let ang : ℕ → ℝ := fun n => (5/6:ℝ)^n * θ
  have l : Tendsto ang atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)).mul_const θ
  have j (n : ℕ) : Allowed (ang n) (ang n) ∧
      Sector.sum w θ p k s e δ collapsed = Sector.sum w (ang n) p k s e δ collapsed := by
    induction n with
    | zero => simpa [ang] using h
    | succ n ih =>
      have m : ang (n+1) = 5/6*ang n := by unfold ang; rw [pow_succ]; ring
      have d : Allowed (ang n) (ang (n+1)) :=
        ⟨ih.1.pos,ih.1.small,ih.1.sector,m.ge,by rw [m];linarith [ih.1.pos]⟩
      exact ⟨d.next,ih.2.trans (slide w p hm hs hk d he.le hd)⟩
  obtain ⟨n,i⟩ := (l.eventually (Sector.same w p hs hk.1 he hd)).exists
  exact (j n).2.trans i
end MWZ.Pure
