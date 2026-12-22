module
public import MWZ.TiltDegree
/-! Simultaneous removal of the two hard time boundaries and a
bound valid before and after their removal. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
variable {n : ℕ} {F : Times n → ℂ} {e s A B : ℝ} {p : Model}

def sampled (G : Cutoffs → ℂ) (u : ℝ × ℝ) : ℂ :=
  if h : u.1 < 0 ∧ u.2 < 0 then G ⟨u.1,u.2,h.1,h.2⟩ else 0

structure Bounded (A : ℝ) (G : Cutoffs → ℂ) : Prop where
  finite : ∀ w, ‖G w‖ ≤ A
  joint : ∃ z, Tendsto (sampled G) ends (𝓝 z) ∧ ‖z‖ ≤ A

lemma Bounded.add {G H : Cutoffs → ℂ} (g : Bounded A G) (h : Bounded B H) :
    Bounded (A+B) (fun w => G w + H w) := by
  obtain ⟨x,t,a⟩ := g.joint
  obtain ⟨y,u,b⟩ := h.joint
  refine ⟨fun w => (norm_add_le _ _).trans (add_le_add (g.finite w) (h.finite w)),
    x+y,(t.add u).congr' ?_,(norm_add_le _ _).trans (add_le_add a b)⟩
  filter_upwards [allowed_ends] with v hv
  simp only [sampled,dite_eq_left hv]

lemma Bounded.mono {G : Cutoffs → ℂ} (g : Bounded A G) (h : A ≤ B) : Bounded B G := by
  obtain ⟨x,t,a⟩ := g.joint
  exact ⟨fun w => (g.finite w).trans h,x,t,a.trans h⟩

lemma joint {G : Cutoffs → ℂ} (g : ∀ w, G w = ∫ y, F y ∂base (window w) n)
    (h : Integrable F (base allTime n)) :
    Bounded (∫ y, ‖F y‖ ∂base allTime n) G := by
  have c (w : Cutoffs) : G w = ∫ y, (box w n).indicator F y ∂base allTime n := by
    rw [g,integral_indicator (Span.box_ms w),cut_eq]
  have b (w : Cutoffs) (y : Times n) : ‖(box w n).indicator F y‖ ≤ ‖F y‖ :=
    norm_indicator_le_norm_self _ _
  refine ⟨fun w => ?_,∫ y, F y ∂base allTime n,?_,norm_integral_le_integral_norm _⟩
  · rw [c]
    exact norm_integral_le_of_norm_le h.norm (Eventually.of_forall (b w))
  have m (v : ℝ × ℝ) : MeasurableSet (@cutAt n v) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have t : Tendsto (fun v => ∫ y, (cutAt v).indicator F y ∂base allTime n)
      ends (𝓝 (∫ y, F y ∂base allTime n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h.norm ?_
    · exact .of_forall fun v => h.aestronglyMeasurable.indicator (m v)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [support n] with y hy
      exact tendsto_const_nhds.congr' ((eventually_in y hy).mono fun _ u =>
        (indicator_of_mem u F).symm)
  apply t.congr'
  filter_upwards [allowed_ends] with v hv
  rw [sampled,dite_eq_left hv,c]
  rfl

def compare (p : Model) (s e : ℝ) (G : Split.Weight n) (i j : Fin n) (w : Cutoffs) :=
  segment w (tilt e G) i j (mode s p.m) - segment w (tilt e G) i j (approxMode s p.m)

lemma delta_eq (hs : 0<s) {G : Split.Weight n} (u : Regular G) (i j : Fin n) (w : Cutoffs) :
    let Y := fun t => switch e t * delta p.m s G i j t
    Integrable Y (base (window w) n) ∧ compare p s e G i j w = ∫ t, Y t ∂base (window w) n := by
  have T : Regular (tilt e G) := fun v a =>
    (show Continuous (switch (n := n) e) by unfold switch length;fun_prop).continuousOn.mul (u v a)
  have m : delta p.m s (tilt e G) i j = fun t => switch e t * delta p.m s G i j t := by
    funext t
    simp only [delta,tilt,Finset.mul_sum,mul_assoc]
  simpa only [m,compare] using Late.finite (m := p.m) (i := i) (j := j) hs (Action.mu_pos p.principal).ne' T w

def size (n : ℕ) := ∫ y, ‖env y‖ ∂base allTime n
def rate (s e : ℝ) := s^2 / e^23

lemma estimate {G : Split.Weight n} (u : Regular G) (i j : Fin n)
    {C : ℝ → ℝ} (hs : 0<s) (he : 0<e) (c : 0 ≤ A)
    (v : ∀ t : Times n, ‖switch e t‖ * C (Span.rad t) ≤ A / e^23)
    (y : ∀ L, 0<L → Major L p.m s (C L) G i j) :
    Bounded (A * size n * rate s e) (compare p s e G i j) := by
  let Y := fun t => switch e t * delta p.m s G i j t
  have b : ∀ᵐ t ∂base allTime n, ‖Y t‖ ≤ (A / e^23 * s^2) * ‖env t‖ := by
    filter_upwards [support n] with t ht
    have u' (r : Fin n) : t r ∈ Ico (-Span.rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t r)),ht r⟩
    have hp : 0 ≤ majorant (Span.rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    unfold Y; rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (y _ (Span.pos t) t u') (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (v t) (sq_nonneg s))
      ((cap_bound t ht).trans (le_abs_self _)) hp (by positivity)
  have k : Integrable (fun t : Times n => (A / e^23 * s^2) * ‖env t‖) (base allTime n) :=
    env_int.norm.const_mul _
  have t : Integrable Y (base allTime n) :=
    k.mono' (meas (fun w => (delta_eq (e := e) (p := p) hs u i j w).1)) b
  refine (joint (fun w => (delta_eq hs u i j w).2) t).mono ?_
  apply (integral_mono_ae t.norm k b).trans
  rw [integral_const_mul,size,rate]
  exact le_of_eq (by ring)
end MWZ.Tilt
