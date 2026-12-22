module
public import MWZ.GeneralDiffTransfer
/-! High-order differences of the true channel error at an arbitrary
positive switch. No value at a zero switch enters this theorem. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.Spectrum (pos0)

lemma diff_pos {a e : ℝ} {M : ℕ} {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} (he : 0≤e)
    (h : ∀ t : ℝ, 0<t → t≤1 → Tendsto (fun n => F n t) atTop (𝓝 (G t)))
    (ha : 0<a) (hM : a + M*e ≤ 1) :
    Tendsto (fun n => diff e (F n) M a) atTop (𝓝 (diff e G M a)) := by
  induction M generalizing a with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero,ExchangeDiff.diff] using h a ha (by simpa using hM)
  | succ m ih =>
    rw [Nat.cast_succ] at hM
    exact (ih ha (by linarith)).sub (ih (add_pos_of_pos_of_nonneg ha he) (by linarith))

theorem uniform_shift {d D θ : ℝ} (h : Allowed θ θ) (p : Model) (hd : 0<d) (hD : 0<D)
    (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ K : Mom, Config d D K → ∀ u : ℝ, 0<u → u≤d/4 →
      ∀ w : Cutoffs, -1≤w.b → ∀ a e : ℝ, 0<a → 0≤e → a+M*e≤1 →
      ‖diff e (remainder w p K u) M a‖ ≤ C*((2*e)^M/(-w.b)^12) := by
  obtain ⟨A,n,j⟩ := GeneralDiff.channel M (D:=D) h p hd (S:=collapsed) (fun _ i => i)
  refine ⟨A+A,by positivity,fun K g u hu sm w hw a e ha he hm => ?_⟩
  have f := diff_pos (F:=fun n t => Sector.sum w θ p K u t 0 collapsed -
    Sector.sum w θ p K (shrink p.m u n) t 0 collapsed) he
    (fun _ t l => compare_phase w h p hd hD g hu sm t l) ha hm
  apply le_of_tendsto f.norm
  have k := shrinking p.m (Action.mu_pos p.principal) hu
  filter_upwards [k.eventually (Ioo_mem_nhdsGT (by positivity : 0<d/4))] with n hn
  rw [diff_sub e (fun t => Sector.sum w θ p K u t 0 collapsed)
    (fun t => Sector.sum w θ p K (shrink p.m u n) t 0 collapsed),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (j w hw g hu sm he ha.le)
    (j w hw g hn.1 hn.2.le he ha.le))

end MWZ.GeneralDiff
