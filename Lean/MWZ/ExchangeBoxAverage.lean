module
public import MWZ.ExchangeBoxWick

/-! Relate the full-time hard integrals to the actual common-start
average of finite Wick windows. The equality holds before soft sampling
at each sufficiently small nonzero momentum and each positive rate. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.Spectrum MWZ.Triad
variable {n : ℕ} {e v : ℝ} {G : Times n → ℂ} {F : Times n → Wave}

lemma damping_nonzero (he : 0<e) (r : ℝ) (hr : 0≤r) : damping e r ≠ 0 := by
  unfold damping
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  exact_mod_cast (show 1+e*r ≠ 0 by positivity)

lemma TimeLimit.local_integrable (he : 0<e) (u : TimeLimit e G) (w : Cutoffs) :
    Integrable G (Window.base (window w) n) := by
  let m := Window.base Tilt.allTime n
  have c : IsCompact (box w n) :=
    isCompact_univ_pi (fun _ => isCompact_Icc (a := w.a) (b := w.b))
  have h : Continuous (fun t : Times n => (damping e ‖t‖)⁻¹) :=
    (show Continuous (fun t : Times n => damping e ‖t‖) by unfold damping; fun_prop).inv₀
      (fun t => damping_nonzero he _ (norm_nonneg t))
  have j : IntegrableOn (Spectrum.weighted e G) (box w n) m := u.1.integrableOn
  rw [← Tilt.cut_eq]
  refine (IntegrableOn.continuousOn_mul h.continuousOn j c).congr ?_
  filter_upwards with t
  exact inv_mul_cancel_left₀ (damping_nonzero he _ (norm_nonneg t)) (G t)

lemma cutoffs_tendsto :
    Tendsto (fun x : ℝ => (-x⁻¹, -x)) pos0 Tilt.ends := by
  refine (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).prodMk ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [neg_zero] using (show Tendsto (fun x : ℝ => x) pos0 (𝓝 0)
      from nhdsWithin_le_nhds).neg
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_lt_zero.mpr (mem_Ioi.mp hx)

def windows (G : Times n → ℂ) (e : ℝ) :=
  SK.observation (Spectrum.integral G) e

theorem TimeLimit.window_limit (he : 0<e) (i : Fin n) (u : TimeLimit e G) :
    SK.Regular (Spectrum.integral G) ∧ Tendsto (windows G e) pos0 (𝓝 (integrated e G)) := by
  refine ⟨finite_reg G (u.local_integrable he), (u.2.comp cutoffs_tendsto).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have neg : -x⁻¹ < 0 ∧ -x < 0 :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr hx.1),neg_lt_zero.mpr hx.1⟩
  simp only [Function.comp_apply,Tilt.sampled,dite_eq_left neg,windows]
  exact (Spectrum.average_eq hx.1 hx.2 e G i (u.local_integrable he _)).symm

def fromWindows (e : ℝ) (F : Times n → Wave) (q : ℝ) :=
  limUnder pos0 (windows (fun t => F t q) e)

theorem AtEnds.average (he : 0<e) (i : Fin n) (h : AtEnds e v F G) :
    (∀ᶠ q in pos0, SK.Regular (Spectrum.integral (fun t => F t q)) ∧
      Tendsto (windows (fun t => F t q) e) pos0 (𝓝 (frontier e F q))) ∧
    Tendsto (sample v (fromWindows e F)) pos0
      (𝓝 (limUnder pos0 (windows G e))) := by
  have u := h.1.mono fun _ k => k.window_limit he i
  refine ⟨u,?_⟩
  rw [(h.2.1.window_limit he i).2.limUnder_eq]
  apply h.2.2.congr'
  filter_upwards [u,(Spectrum.shrink (show 0 < dilation v from Real.exp_pos _)).eventually u]
    with q x y
  simp only [Triad.sample,fromWindows,x.2.limUnder_eq,y.2.limUnder_eq,frontier]

/-- For each sign of the target frequency, compare the moving and
frozen Wick entries after, not before, taking the window limit. -/
def Stable (e v : ℝ) (F H : Times n → Wave) (G : Times n → ℂ) : Prop :=
  AtEnds e v F G ∧ AtEnds e v H G ∧
  (∀ᶠ q in pos0, Tendsto (windows (fun t => F t q) e) pos0 (𝓝 (frontier e F q)) ∧
    Tendsto (windows (fun t => H t q) e) pos0 (𝓝 (frontier e H q))) ∧
  Tendsto (sample v (fromWindows e F)) pos0 (𝓝 (integrated e G)) ∧
  Tendsto (fun q => Triad.sample v (fromWindows e F) q - Triad.sample v (fromWindows e H) q)
    pos0 (𝓝 0)

theorem stable {H : Times n → Wave} (he : 0<e) (i : Fin n)
    (f : AtEnds e v F G) (h : AtEnds e v H G) : Stable e v F H G := by
  obtain ⟨uf,tf⟩ := f.average he i
  obtain ⟨uh,th⟩ := h.average he i
  refine ⟨f,h,?_,?_,?_⟩
  · filter_upwards [uf,uh] with q a b
    exact ⟨a.2,b.2⟩
  · rwa [(f.2.1.window_limit he i).2.limUnder_eq] at tf
  · simpa only [sub_self] using tf.sub th

end MWZ.ExchangeBox
