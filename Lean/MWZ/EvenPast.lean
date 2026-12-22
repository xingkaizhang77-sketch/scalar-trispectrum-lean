module
public import MWZ.EvenFar
/-! Uniform removal of the early tail of the cubic term. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late MWZ.Tilt
variable {G : Weight n} (m : ℝ)

def trunk (e : ℝ) (G : Weight n) (r : Fin n) (y : Times n) :=
  ∑ s, Tilt.tilt e G s y * Mean.plain p q m (s r) (y r)

lemma past_ok (he : 0<e) (r : Fin n)
    (hf : ∀ w, acceptable w G) (hg : ∀ u, Uniform (G u)) (u : Signs n) :
    Integrable (fun y => Tilt.tilt e G u y * Mean.plain p q m (u r) (y r))
      (Window.base (past w.b) n) := by
  rw [← tilt_aux he.le]
  let F := fun y => damp e (aux e G) u y * Mean.plain p q m (u r) (y r)
  have := total w.hb
  let J (h : ℝ) := (box (back w h) n).indicator F
  have j (h : ℝ) : Integrable (J h) (Window.base (past w.b) n) :=
    slice w h (plain_int _ p m q r (Tilt.regular he.le (hf _)) u _)
  obtain ⟨C,c,v⟩ := dominate he ((Tilt.bound he.le hg (a:=u) w.hb).mul (plain_bound w p m q (u r) r))
  have b : ∀ y ∈ region w.b n, ‖F y‖*rad y^2 ≤ C := by
    simpa only [F,damp,mul_assoc] using v
  apply (integrable_const C).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (fun h => (j h).aestronglyMeasurable)
    filter_upwards [supp _ w.hb] with y hy
    exact tendsto_const_nhds.congr' ((enters w y hy).mono fun h a =>
      (indicator_of_mem a F).symm)
  · filter_upwards [supp _ w.hb] with y hy
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (big y))).trans (b y hy)

def magnitude :=
  ‖∑ u : Bool, let v := index p.m u
    (-deltaWeight p.m 1 u u)*I*plainCoef p*(extNorm m^2 / Clock.s (Split.freq p q+v))‖
lemma trunk_norm (r : Fin n) {y : Times n} (hy : Tilt.neg y) :
    ‖trunk p q m e G r y‖ = ‖Tilt.switch e y‖ * ‖∑ s, G s y‖ * magnitude p q m := by
  simp only [trunk,Mean.plain,Trace.directPhase,Tilt.tilt,← Finset.sum_mul,← Finset.mul_sum,
    norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (hy r)),
    show (ix (Split.freq p q)).re = 0 by simp [ix],Real.rpow_zero,mul_one,magnitude]

theorem past_limit (ha : a<0) (he : 0<e) (he' : e≤1) (r : Fin n)
    (hf : ∀ w, acceptable w G) (hg : ∀ u, Uniform (G u))
    {d : ℕ} {C : ℝ → ℝ} (c : Degree d C)
    (v : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ u, t u ∈ Ico (-L) 0) →
      earlyZone t → ‖∑ s, G s t‖ ≤ C L * Window.Late.majorant L t) :
    Tendsto (fun x : ℝ × ℝ => (against (R a x) (Tilt.tilt e G) r (Mean.plain p q m) -
      Tilt.first (W a x.2) p q m e G r)/(x.1:ℂ)^(3/2:ℂ)) joint (𝓝 0) := by
  obtain ⟨A,b,h⟩ := degree_bound ((c.mul (Degree.const (magnitude p q m))).mul (Degree.var.pow 2))
  have g (b : ℝ) (hb : b<0) : Integrable (trunk p q m e G r) (Window.base (past b) n) :=
    integrable_finsetSum _ (fun u _ => past_ok (restrictTo a b ha hb) p q m he r hf hg u)
  have z (t : Times n) (ht : Tilt.neg t) (j : earlyZone t) :
      ‖trunk p q m e G r t‖ * rad t ^ 2 ≤ A/e^(d+0+1*2) * ‖Tilt.env t‖ := by
    have w (i : Fin n) : t i ∈ Ico (-rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
    have u : 0 ≤ Window.Late.majorant (rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    have m0 : 0 ≤ magnitude p q m := norm_nonneg _
    rw [trunk_norm p q m r ht]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (v _ (big t) t w j) (norm_nonneg _)) m0) (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul (h e he he' n t) ((cap_bound t ht).trans (le_abs_self _)) u (by positivity))
    exact le_of_eq (by ring)
  apply (gap_limit ha g (by positivity) z).congr'
  filter_upwards [start] with x hx
  have b' (s : Signs n) : Integrable
      (fun y => Tilt.tilt e G s y * Mean.plain p q m (s r) (y r))
      (Window.base (window (R a x)) n) := by
    rw [← tilt_aux he.le]
    exact plain_int _ p m q r (Tilt.regular he.le (hf _)) s _
  have c' (s : Signs n) : Integrable
      (fun y => Tilt.tilt e G s y * Mean.plain p q m (s r) (y r))
      (Window.base (past x.2) n) :=
    past_ok (restrictTo a x.2 ha hx.2) p q m he r hf hg s
  simp only [trunk,integral_finsetSum _ (fun s _ => b' s),integral_finsetSum _ (fun s _ => c' s)]
  rw [window_eq ha hx.2]
  rfl

end MWZ.Even
