module
public import MWZ.SpanTail
/-! Integrate the normalized remainder on the expanding later window. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q : Bool) {n : ℕ} {G : Weight n} {e h : ℝ}

lemma start_eq (hh : 0<h) : w.a = h*(back w h).a := by
  rw [back,dite_eq_left hh]
  change w.a = h*(w.a/h)
  field_simp

lemma env (t : Times n) (r : Fin n) (ht : t r < 0) :
    ‖Trace.envelope (t r)‖ ≤ rad t ^ 2 := by
  rw [Trace.envelope,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (neg_pos.mpr ht).le ((neg_le_abs _).trans (size t r))
    (by norm_num : 0 ≤ ((3/2:ℂ).re))).trans
      (Real.rpow_le_rpow_of_exponent_le (big t) (by norm_num))

lemma same (h : ℝ) :
    Mean.normalized (back w h) p hi hj q w.ha h = Mean.normalized w p hi hj q w.ha h := by
  funext b t
  simp only [Mean.normalized,past_eq]

lemma test (he : 0<e) (eq : mag i = mag j) (r : Fin n) (hf : ∀ w, acceptable w G)
    (u : Signs n) (hg : Growth w.b (G u)) :
    Tendsto (fun h => ∫ y, damp e G u y * Mean.normalized w p hi hj q w.ha h (u r) (y r)
      ∂Window.base (window (back w h)) n) (𝓝[>] 0) (𝓝 0) := by
  have := total w.hb
  let F := fun h (y : Times n) => damp e G u y * Mean.normalized w p hi hj q w.ha h (u r) (y r)
  let R := fun h => (box (back w h) n).indicator (F h)
  obtain ⟨C,c,a⟩ := bound p hj q (u r) hi w
  obtain ⟨D,d,g⟩ := dominate he hg
  have t : (0:ℂ) = ∫ _y, (0:ℂ) ∂Window.base (past w.b) n := by simp
  conv_rhs => rw [t]
  have l (h : ℝ) : (∫ y, R h y ∂Window.base (past w.b) n) =
      ∫ y, F h y ∂Window.base (window (back w h)) n := crop w (F h) h
  change Tendsto (fun h => ∫ y, F h y ∂Window.base (window (back w h)) n) _ _
  simp_rw [← l]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_const (C*D)) ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have g' := Mean.test_int (back w h) p hi hj q w.ha eq hh (start_eq w hh).le r
      (reg _ G (hf _) e) u
    rw [same] at g'
    exact (slice w h g').aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,a] with h hh ha
    filter_upwards [supp _ w.hb] with y hy
    by_cases z : y ∈ box (back w h) n
    · have b := z r (mem_univ _)
      rw [back,dite_eq_left (mem_Ioi.mp hh)] at b
      rw [show R h y = F h y from indicator_of_mem z _]
      unfold F
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left ((ha (y r) b).trans (mul_le_mul_of_nonneg_left
        (env y r (inside w.hb hy r).2) c.le)) (norm_nonneg _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (g y hy) c.le
    · simp only [R,indicator_of_notMem z,norm_zero]
      positivity
  · filter_upwards [supp _ w.hb] with y hy
    have k := (Mean.point w p hi hj q (u r) w.ha eq (inside w.hb hy r).2).const_mul (damp e G u y)
    rw [mul_zero] at k
    exact k.congr' ((enters w y hy).mono fun h v => (indicator_of_mem v (F h)).symm)

theorem tests (he : 0<e) (eq : mag i = mag j) (r : Fin n) (hf : ∀ w, acceptable w G)
    (hg : ∀ u, Growth w.b (G u)) :
    Tendsto (fun h => against (back w h) (damp e G) r
       (Mean.normalized w p hi hj q w.ha h)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [against,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun u _ => test w p hi hj q he eq r hf u (hg u))
end MWZ.Span
