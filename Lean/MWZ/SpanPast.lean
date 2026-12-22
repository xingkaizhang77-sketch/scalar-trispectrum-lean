module
public import MWZ.SpanTest
/-! The h^3 coefficient is integrated over the entire past. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) (k : ℝ) (q : Bool)
    {n : ℕ} {G : Weight n} {e h : ℝ}

def leadingAt (e : ℝ) (G : Weight n) (r : Fin n) :=
  ∑ u : Signs n, ∫ y, damp e G u y * Mean.plain p q k (u r) (y r) ∂Window.base (past w.b) n

lemma plain_bound (b : Bool) (r : Fin n) :
    Growth w.b (fun t => Mean.plain p q k b (t r)) := by
  suffices u : ∀ C : ℂ, Growth w.b (fun t => C * Bulk.power (ix (Split.freq p q)) (t r)) from u _
  intro C
  refine ⟨‖C‖,0,norm_nonneg _,?_⟩
  · intro y hy
    rw [norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (inside w.hb hy r).2),
      show (ix (Split.freq p q)).re = 0 by simp [ix],Real.rpow_zero,pow_zero]

lemma plain_int (r : Fin n) (hf : acceptable w G) (u : Signs n) (e : ℝ) :
    Integrable (fun y => damp e G u y * Mean.plain p q k (u r) (y r))
      (Window.base (window w) n) := by
  have m : ContinuousOn (Mean.plain p q k (u r)) (Icc w.a w.b) := by
    unfold Mean.plain Trace.directPhase
    exact (Mean.power w _).const_mul _
  exact on_box ((reg w G hf e u).mul (m.comp (continuous_apply r).continuousOn
    (fun _ ht => ht r (mem_univ _))))

lemma plain_error (he : 0<e) (r : Fin n) (hf : ∀ w, acceptable w G)
    (u : Signs n) (hg : Growth w.b (G u)) :
    let F := fun t => damp e G u t * Mean.plain p q k (u r) (t r)
    Tendsto (fun h : ℝ => ((∫ y, F y ∂Window.base (window (back w h)) n) -
      ∫ y, F y ∂Window.base (past w.b) n) / (h:ℂ)^(3/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,c,u⟩ := dominate he (hg.mul (plain_bound w p k q (u r) r))
  exact tail w (fun h => plain_int _ p k q r (hf _) _ _) c (by simpa only [damp,mul_assoc] using u)

theorem tails (he : 0<e) (r : Fin n) (hf : ∀ w, acceptable w G)
    (hg : ∀ u, Growth w.b (G u)) :
    Tendsto (fun h : ℝ => (against (back w h) (damp e G) r (Mean.plain p q k) -
       leadingAt w p k q e G r)/(h:ℂ)^(3/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [against,leadingAt,← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun u _ => plain_error w p k q he r hf u (hg u))
end MWZ.Span
