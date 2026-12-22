module
public import MWZ.GeneralDiffChannel
public import MWZ.GeneralRealEnds
/-! Transfer the high differences to the actual minus asymptotic channel.
Only the momentum of the central line varies along the auxiliary sequence.
The four external vectors are kept fixed throughout. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.Spectrum (pos0)
open MWZ.Moving MWZ.Probe

variable {d D θ u e : ℝ} {K : Mom} (w : Cutoffs) (h : Allowed θ θ)
  (p : Model) (hd : 0<d) (hD : 0<D) (cfg : Config d D K) (hu : 0<u)
  (sm : u≤d/4) (he : 0<e) (le : e≤1)

lemma phase (e : ℝ) (K : Mom) (hu : 0<u) (n : ℕ) :
    Sample.together w p e 0 K (shrink p.m u n) = Sample.together w p e 0 K u := by
  have j {v : ℝ} (hv : 0<v) :
      Sample.together w p e 0 K (period p.m v) = Sample.together w p e 0 K v := by
    simp only [Sample.together,Sample.fourTerms,period,
      Sample.piece_step w p e 0 _ (shift_pos p.m hv),Sample.piece_step w p e 0 _ hv,neg_neg]
  induction n with
  | zero => simp [shrink]
  | succ n ih =>
    rw [← j (smaller p.m hu (n+1)),
      show period p.m (shrink p.m u (n+1)) = shrink p.m u n by
        have b : gain p.m ≠ 0 := by unfold gain; positivity
        rw [show ∀ y, period p.m y = y * gain p.m by intro y; unfold period Moving.shift gain; ring]
        simp only [shrink,pow_succ]
        field_simp]
    exact ih

include hd hD cfg hu he le
lemma error_limit :
    Tendsto (fun x => Sample.error p K u e 0 (Sector.clip w x)) atBot
      (𝓝 (remainder w p K u e)) := by
  obtain ⟨_,_,a⟩ := GeneralReal.estimate p hd hD
  exact (a K cfg.1 u hu e he le).past w

include h sm
lemma approx_limit :
    Tendsto (fun x => Sample.channel p K (BD.Schlafli.approxMode u p.m) e 0 collapsed
      (Sector.clip w x)) atBot (𝓝 (Sector.sum w θ p K u e 0 collapsed - remainder w p K u e)) := by
  apply ((axis w h p hd cfg hu sm he).sub (error_limit w p hd hD cfg hu he le)).congr
  intro y
  simp only [Sector.start,Sample.error,sub_sub_cancel]

lemma compare_phase :
    Tendsto (fun n =>
        Sector.sum w θ p K u e 0 collapsed - Sector.sum w θ p K (shrink p.m u n) e 0 collapsed)
      atTop (𝓝 (remainder w p K u e)) := by
  obtain ⟨C,_,g⟩ := GeneralReal.estimate p hd hD
  have m := shrinking p.m (Action.mu_pos p.principal) hu
  have y₀ : Tendsto (fun n => C*Tilt.rate (shrink p.m u n) e) atTop (𝓝 0) := by
    simpa only [Tilt.rate,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero] using
      (((m.mono_right nhdsWithin_le_nhds).pow 2).div_const (e^23)).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ y₀
  filter_upwards [m.eventually (Ioo_mem_nhdsGT (by positivity : 0<d/4))] with n hn
  have a := approx_limit w h p hd hD cfg hn.1 hn.2.le he le
  have b := approx_limit w h p hd hD cfg hu sm he le
  have f := tendsto_nhds_unique (a.congr (f₂:=fun x => Sample.channel p K
    (BD.Schlafli.approxMode u p.m) e 0 collapsed (Sector.clip w x)) (fun y => by
      rw [Sample.channel_eq _ _ _ _ hn.1 hd cfg.1 cfg.2.1,
        Sample.channel_eq _ _ _ _ hu hd cfg.1 cfg.2.1,phase _ p e K hu n])) b
  rw [sub_right_comm,← f,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (g K cfg.1 _ hn.1 e he le).bound w

end MWZ.GeneralDiff
