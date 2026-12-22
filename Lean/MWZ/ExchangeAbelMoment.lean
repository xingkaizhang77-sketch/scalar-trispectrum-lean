module
public import MWZ.ExchangeAbelPast
/-! Fourier moments on the far past for smooth sources. The damping is
removed at fixed nonzero soft momentum before the soft limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum

variable {U V : Wave} {r C x : ℝ} {w v : ℂ} {K : Wave}

lemma zero_entry (n : ℕ) (w : ℂ) (U : Wave) (x : ℝ) :
    entry n 0 w U x = (x:ℂ)^n * exp (w*x) * U x / (x:ℂ)^4 := by
  simp [entry,pw,Bulk.power]

variable {z : ℂ}

lemma step_deriv (n : ℕ) (z w : ℂ) (hx : x≤ -1)
    (u : HasDerivAt U (V x / (x:ℂ)) x) :
    HasDerivAt (entry (n+1) z w U)
      (((n:ℂ)+z-3)*entry n z w U x + w*entry (n+1) z w U x + entry n z w V x) x := by
  have h := ofReal_ne_zero.mpr (neg hx).ne
  have l := dreal x
  apply (((((l.pow (n+1)).mul (power_deriv z x (neg hx))).mul
    ((l.const_mul w).cexp)).mul u).div (l.pow 4) (pow_ne_zero _ h)).congr_deriv
  simp only [entry,pw,Pi.mul_apply,Pi.pow_apply,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
  field_simp
  ring

lemma step (n : ℕ) (z : ℂ) (hw : 0<w.re) (g : Growth U r C)
    (u : ∀ x : ℝ, x≤ -1 → HasDerivAt U (V x / (x:ℂ)) x)
    (j : IntegrableOn (entry n z w V) (Iic (-1))) :
    moment (n+1) z w U =
      (entry (n+1) z w U (-1) - ((n:ℂ)+z-3)*moment n z w U - moment n z w V)/w := by
  have h := g.integrable n z hw
  have l := g.integrable (n+1) z hw
  have a := h.const_mul ((n:ℂ)+z-3)
  have b := l.const_mul w
  have i := integral_Iic_of_hasDerivAt_of_tendsto'
    (f := entry (n+1) z w U)
    (f' := fun x => ((n:ℂ)+z-3)*entry n z w U x + w*entry (n+1) z w U x + entry n z w V x)
    (fun x hx => step_deriv n z w hx (u x hx)) ((a.add b).add j)
    (g.decay (n+1) 4 z hw)
  have c : Integrable (fun x => ((n:ℂ)+z-3)*entry n z w U x + w*entry (n+1) z w U x)
      (volume.restrict (Iic (-1))) := a.add b
  rw [integral_add c j,integral_add a b,integral_const_mul,integral_const_mul,sub_zero] at i
  have m : w≠0 := by intro e; simp [e] at hw
  rw [eq_div_iff m]
  unfold moment
  linear_combination i

lemma past_rpow {s : ℝ} (hs : s< -1) :
    IntegrableOn (fun x : ℝ => (-x)^s) (Iic (-1:ℝ)) := by
  have g := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr (integrableOn_Ioi_rpow_of_lt hs (show (0:ℝ)<1/2 by norm_num))
  exact g.mono_set fun t ht => by change 1/2 < -t; linarith [mem_Iic.mp ht]

lemma low_bound (g : Growth U r C) (hx : x≤ -1) (hw : 0≤w.re) :
    ‖entry 0 z w U x‖ ≤ C * (-x)^(z.re+r-4) := by
  have a := g.pw_bound hx 0 4 z w
  simp only [Nat.cast_zero,zero_add,Nat.cast_ofNat] at a
  apply a.trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (Real.rpow_nonneg (neg_pos.mpr (neg hx)).le _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw (neg hx).le))) g.pos

lemma low_tendsto {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {W : ι → ℂ}
    (g : Growth U r C) (hz : z.re+r < 3) (d : Tendsto W l (𝓝 v)) (hw : ∀ᶠ j in l, 0≤(W j).re) :
    Tendsto (fun j => moment 0 z (W j) U) l (𝓝 (moment 0 z v U)) := by
  have j : z.re+r-4 < -1 := by linarith
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ((past_rpow j).const_mul C) ?_
  · exact .of_forall fun j => ((cont_entry _ _ _ g.cont).mono
      (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic
  · exact hw.mono fun _ hj => (ae_restrict_mem measurableSet_Iic).mono
      fun _ hx => low_bound g hx hj
  · refine .of_forall fun x => ?_
    simp only [entry,pw]
    exact (((d.mul_const (x:ℂ)).cexp.const_mul _).mul_const _).div_const _

lemma low_eval (g : Growth U r C) (hz : z.re+r < 3) (hK : ∀ q, (K q).re=0) (q : ℝ) :
    Tendsto (fun e => moment 0 z (freq K q e) U) pos0 (𝓝 (moment 0 z (K q) U)) := by
  have a : Tendsto (fun e => freq K q e) pos0 (𝓝 (K q)) := by
    simpa [freq] using (((continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))).add_const (K q))
  exact low_tendsto g hz a (Eventually.mono self_mem_nhdsWithin fun _ he =>
    (freq_pos hK q (mem_Ioi.mp he)).le)

lemma low_const : Growth (fun _ => 1) 0 1 := by
  exact ⟨continuousOn_const,one_pos.le,fun _ _ => by simp⟩

lemma value_reads (n : ℕ) (z : ℂ) (d : Tendsto K pos0 (𝓝 v)) :
    Reads (fun q e => entry n z (freq K q e) U (-1))
      (entry n z v U (-1)) := by
  simp only [entry,pw]
  exact ((((const _).mul (((frequency d).mul (const _)).exp)).mul (const _)).div
    (const _) (by norm_num))

def plain : ℕ → ℂ → ℂ → ℂ
| 0, z, v => moment 0 z v (fun _ => 1)
| n+1,z,v => (entry (n+1) z v (fun _ => 1) (-1) - ((n:ℂ)+z-3) * plain n z v)/v

theorem plain_reads (n : ℕ) (z : ℂ) (hz : z.re<3) (hK : ∀ q, (K q).re=0)
    (d : Tendsto K pos0 (𝓝 v)) (hv : v≠0) :
    Reads (fun q e => moment n z (freq K q e) (fun _ => 1)) (plain n z v) := by
  induction n with
  | zero =>
    have b : z.re+0 < 3 := by linarith
    exact ⟨fun q => moment 0 z (K q) (fun _ => 1),.of_forall (low_eval low_const b hK),
      low_tendsto low_const b d (.of_forall fun q => (hK q).ge)⟩
  | succ n h =>
    have a := ((value_reads (U:=fun _ => 1) (n+1) z d).sub
      ((const ((n:ℂ)+z-3)).mul h)).div (frequency d) hv
    refine a.congr (.of_forall fun q => ?_)
    filter_upwards [self_mem_nhdsWithin] with e he
    have t : ∀ x : ℝ, x≤ -1 → HasDerivAt (fun _ => (1:ℂ)) ((0:ℂ) / (x:ℂ)) x := by
      intro x _
      rw [zero_div]
      exact hasDerivAt_const _ _
    have j : IntegrableOn (entry n z (freq K q e) (fun _ => 0)) (Iic (-1)) := by
      simp [IntegrableOn,show entry n z (freq K q e) (fun _ => 0) = 0 by ext; simp [entry]]
    rw [step n z (freq_pos hK q (mem_Ioi.mp he)) low_const (V:=fun _ => 0) t j,
      show moment n z (freq K q e) (fun _ => 0) = 0 by simp [moment,entry],sub_zero]
end MWZ.ExchangeAbel
