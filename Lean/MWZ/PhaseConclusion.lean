module
public import MWZ.PhaseRead
/-! Approach the soft limit along each fixed logarithmic phase. The
initial choice s is arbitrary, so the statement recovers a waveform. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Link MWZ.Moving
variable {s m : ℝ}

def path (m s : ℝ) (j : ℕ) := s * (gain m)⁻¹ ^ j

lemma approach (hm : 0<m) (hs : 0<s) : Tendsto (path m s) atTop (𝓝[>] 0) := by
  have a : 1<gain m := one_lt_pow₀ (Real.one_lt_exp_iff.mpr (by positivity)) (by decide)
  have b := one_pos.trans a
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,.of_forall (fun _ => mul_pos hs (pow_pos (inv_pos.mpr b) _))⟩
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr b.le) (inv_lt_one_of_one_lt₀ a)).const_mul s

lemma step (m s : ℝ) (j : ℕ) : period m (path m s (j+1)) = path m s j := by
  have b : gain m ≠ 0 := by unfold gain; positivity
  rw [show ∀ x, period m x = x*gain m from fun x => by unfold period shift gain;ring]
  unfold path
  rw [pow_succ,mul_assoc,mul_assoc,inv_mul_cancel₀ b,mul_one]

variable (p : Model)
theorem cycles (K : Mom) (hs : 0<s) (l r : Cutoffs) (j : ℕ) :
    diagonal p (path p.m s j) K l r = diagonal p s K l r := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    have hm : 0 < p.m := Action.mu_pos p.principal
    have h : 0<path p.m s (j+1) := by unfold path gain; positivity
    have a (b u : Bool) : amp (path p.m s j) p.m b u = -amp (path p.m s (j+1)) p.m b u := by
      rw [← step p.m s j,period,step_amp hm (shift_pos p.m h),step_amp hm h,← mul_assoc]
      cases u <;> simp [← sq,I_sq]
    rw [← ih]
    simp only [diagonal,paired,a,neg_mul_neg]

def source (Y : ℝ → MWZ.Late.Legs) (w : Cutoffs) (s : ℝ) (j : ℕ) :=
  test p.m (path p.m s j) (fun t => dyson4 w p p.BG (Y t))

theorem signal {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ}
    (H : Family Y X a d D) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hs : 0 < s) (ha : p.α ≠ 0) :
    (∀ w : Cutoffs, Tendsto (source p Y w s) atTop (𝓝 (diagonal p s (X 0) w w))) ∧
    (∀ z, Twice (diagonal p s (X 0)) z ↔ z = printed p s (X 0)) := by
  constructor
  · intro w
    have v := (full_window H p g pot hg w).comp
      (approach (m:=p.m) (Action.mu_pos p.principal) hs)
    have u := v.add_const (diagonal p s (X 0) w w)
    rw [zero_add] at u
    apply u.congr
    intro j
    simp only [Function.comp_apply,cycles p _ hs,sub_add_cancel,source]
  · intro z
    have t := read_pair p H hs ha
    exact ⟨fun a => a.unique t,fun e => e.symm ▸ t⟩
end MWZ.Probe
