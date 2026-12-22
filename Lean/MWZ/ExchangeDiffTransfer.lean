module
public import MWZ.ExchangeDiffChannel
/-! Transfer the ray difference estimate to the leading term by sampling
along a phase-preserving sequence. This argument requires no estimate on
a differentiated Hankel mode. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Pure MWZ.Exchange

variable {e x C : ℝ} {M : ℕ} {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
lemma diff_limit (he : 0≤e)
    (h : ∀ t : ℝ, 0≤t → t≤1 → Tendsto (fun n => F n t) atTop (𝓝 (G t)))
    (hx : 0≤x) (hM : x + M*e ≤ 1) :
    Tendsto (fun n => diff e (F n) M x) atTop (𝓝 (diff e G M x)) := by
  induction M generalizing x with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero,diff] using h x hx (by simpa using hM)
  | succ m ih =>
    rw [Nat.cast_succ] at hM
    exact (ih hx (by linarith)).sub (ih (add_nonneg hx he) (by linarith))

lemma diff_clip (G : ℝ → ℂ) (he : 0≤e) (hx : e≤x) (hM : x+M*e≤1)
    (u : ∀ t : ℝ, e≤t → t≤1 → ‖G t‖ ≤ C) :
    ‖diff e G M x‖ ≤ 2^M * C := by
  induction M generalizing x with
  | zero => simpa only [diff,pow_zero,one_mul] using u x hx (by simpa using hM)
  | succ m ih =>
    rw [Nat.cast_succ] at hM
    rw [diff,pow_succ]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (ih hx (by linarith)) (ih (show e≤x+e by linarith) (by linarith))).trans
      (le_of_eq (by ring))

lemma extrapolate (G : ℝ → ℂ) (he : 0≤e) (hM : M*e≤1) (hc : 0≤C)
    (u : ∀ t : ℝ, e≤t → t≤1 → ‖G t‖ ≤ C) :
    ‖G 0 - diff e G M 0‖ ≤ 2^M * C := by
  induction M with
  | zero => simpa [diff] using hc
  | succ m ih =>
    rw [Nat.cast_succ] at hM
    rw [diff,zero_add,sub_sub_eq_add_sub]
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    exact (add_le_add (ih (by linarith))
      (diff_clip G he (le_refl _) (show e+m*e≤1 by linarith) u)).trans (le_of_eq (by rw [pow_succ]; ring))

variable (w : Cutoffs) {θ k r s : ℝ} (h : Allowed θ θ) (p : Model)
  (hk : 0<k) (hr : 0<r) (hs : 0<s) (b : Bool)

def leadingRay (w : Cutoffs) (p : Model) (k r : ℝ) (b : Bool) (s t : ℝ) :=
  if t=0 then Exchange.baseTerm w p k r b s else target w p k r t 0 s b

def remainder (w : Cutoffs) (θ : ℝ) (p : Model) (k r : ℝ) (b : Bool) (s t : ℝ) :=
  six w p k r t 0 θ s b - leadingRay w p k r b s t

lemma at_zero : remainder w θ p k r b s 0 =
    Exchange.physical w θ p k r b s - Exchange.baseTerm w p k r b s := by
  simp only [remainder,leadingRay,ite_true,Exchange.physical]

include h hk hr hs
lemma frozen (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    Tendsto (fun n => six w p k r t 0 θ (shrink p.m s n) b) atTop
      (𝓝 (leadingRay w p k r b s t)) := by
  unfold leadingRay
  split
  next z =>
    subst t
    have m := shrinking p.m (Action.mu_pos p.principal) hs
    have j := (past_first w h p hk hr b).comp m
    have d (n : ℕ) : Exchange.baseTerm w p k r b (shrink p.m s n) =
        Exchange.baseTerm w p k r b s := by
      unfold Exchange.baseTerm target
      simp only [turns p _ b hs n]
    rw [← tendsto_sub_nhds_zero_iff]
    exact j.congr (fun n => by simp only [Function.comp_apply,d,Exchange.physical])
  next z =>
    exact compare_phase w h p hk hr hs b (lt_of_le_of_ne ht (Ne.symm z)) ht'

omit hs in
theorem uniform_shift (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w : Cutoffs, -1≤w.b → ∀ a e : ℝ, 0≤a → 0≤e → a+M*e≤1 →
      ‖diff e (remainder w θ p k r b s) M a‖ ≤ C*((2*e)^M/(-w.b)^12) := by
  obtain ⟨A,ha,j⟩ := ExchangeDiff.six_shift M h p hk hr b
  refine ⟨A+A,by positivity,?_⟩
  filter_upwards [j,self_mem_nhdsWithin] with s js hs
  intro w hw a e h₀ he hm
  have t := shrinking p.m (Action.mu_pos p.principal) (mem_Ioi.mp hs)
  have l := diff_limit (F := fun n a => six w p k r a 0 θ (shrink p.m s n) b)
    he (frozen w h p hk hr (mem_Ioi.mp hs) b) h₀ hm
  have v := le_of_tendsto l.norm ((t.eventually j).mono fun n hn => hn w hw a e h₀ he)
  unfold remainder
  rw [diff_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (js w hw a e h₀ he) v)

omit hs in
theorem uniform_error (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w : Cutoffs, -1≤w.b → ∀ e : ℝ, 0≤e → M*e≤1 →
      ‖diff e (remainder w θ p k r b s) M 0‖ ≤ C*((2*e)^M/(-w.b)^12) := by
  obtain ⟨C,n,u⟩ := uniform_shift h p hk hr b M
  exact ⟨C,n,u.mono (fun _ f w hw e he hm => f w hw 0 e le_rfl he (by simpa using hm))⟩

end MWZ.ExchangeDiff
