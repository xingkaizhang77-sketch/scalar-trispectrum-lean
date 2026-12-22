module
public import MWZ.SpectrumTail
/-! Additivity of the verified correspondence, before using any
closed-form result for the finite-window calculation. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split

structure Matches (F : Cutoffs → ℂ) (G : InIn.Reg) : Prop where
  regular : SK.Regular F
  error : ∀ e : ℝ, 0<e →
    Tendsto (fun x => observation F e x - G e x) (𝓝[>] 0) (𝓝 0)

variable {F H : Cutoffs → ℂ} {G J : InIn.Reg}
lemma Matches.add (i : Matches F G) (j : Matches H J) :
    Matches (fun w => F w + H w) (fun e x => G e x + J e x) := by
  constructor
  · intro e a he ha hs
    have m (t : ℝ) : sampleAt (fun w => F w + H w) a t =
        sampleAt F a t + sampleAt H a t := by unfold sampleAt;split <;> simp
    simp only [m,mul_add]
    exact (i.regular e a he ha hs).add (j.regular e a he ha hs)
  · intro e he
    have g := (i.error e he).add (j.error e he)
    rw [zero_add] at g
    apply g.congr'
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with x hx
    have u := Shared.add_eval i.regular j.regular he hx.1 hx.2
    change _ = observation (F+H) e x - _
    rw [u]
    abel

lemma Matches.zero : Matches (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨Reads.zero.1,fun e _ => tendsto_const_nhds.congr ?_⟩
  intro t
  have g : sampleAt (fun _ => (0:ℂ)) t = fun _ => 0 := by
    funext y
    unfold sampleAt
    split <;> rfl
  simp [observation,InIn.average,g]

lemma Matches.sum {ι : Type} [Fintype ι] {A : ι → Cutoffs → ℂ} {B : ι → InIn.Reg}
    (h : ∀ i, Matches (A i) (B i)) :
    Matches (fun w => ∑ i, A i w) (fun e x => ∑ i, B i e x) := by
  classical
  suffices u : ∀ s : Finset ι,
      Matches (fun w => ∑ i ∈ s, A i w) (fun e x => ∑ i ∈ s, B i e x) from u _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Matches.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem Matches.read (u : Matches F G) {z : ℂ} (h : Reads F z) : Evaluates G z := by
  obtain ⟨_,L,g,k⟩ := h
  refine ⟨L,fun e he => ?_,k⟩
  have t := (g e he).sub (u.error e he)
  simpa only [sub_sub_cancel,sub_zero] using t

theorem single_match {n : ℕ} (r : Fin n) {f : Times n → ℂ}
    (g : ∀ w, ContinuousOn f (box w n)) (u : Uniform f) : Matches (integral f) (full f) := by
  refine ⟨finite_reg f (fun w => on_box (g w)),fun e he => ?_⟩
  obtain ⟨C,c⟩ := difference g u he
  have t := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul C
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with x hx
  rw [average_eq hx.1 hx.2 e f r (on_box (g _))]
  exact c x hx.1
end MWZ.Spectrum
