module
public import MWZ.PulseStart
/-! For a zero linear frequency the shared Abel average has a growing
complex power. A finite value on this test would contradict Γ ≠ 0. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000

theorem growth (z : ℂ) {e : ℝ} (he : 0<e) :
    moment z 0 e = (e:ℂ)^(-z) * Gamma (z+2) := by
  simp only [moment,tilt,ofReal_zero,mul_zero,add_zero]
  rw [← mul_assoc,← cpow_natCast,← cpow_add _ _ (ofReal_ne_zero.mpr he.ne')]
  push_cast
  ring_nf

lemma to_zero {z : ℂ} (hz : 0<z.re) :
    Tendsto (fun e : ℝ => (e:ℂ)^z) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have a := (Real.continuousAt_rpow_const 0 z.re (Or.inr hz.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow hz.ne'] at a
  exact a.congr' (eventually_mem_nhdsWithin.mono fun _ he =>
    (norm_cpow_eq_rpow_re_of_pos he z).symm)

lemma impossible {z : ℂ} (hz : 0 < z.re) (x : ℂ) :
    ¬ Reads (fun w => tone z 0 (-w.a)) x := by
  rintro ⟨_,J,hj,j⟩
  have g := (to_zero hz).mul j
  rw [zero_mul] at g
  have q : Tendsto (fun _ : ℝ => Gamma (z+2)) (𝓝[>] 0) (𝓝 0) := by
    apply g.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have a := mem_Ioi.mp he
    rw [tendsto_nhds_unique (hj e a) (average_tone hz 0 a),growth _ a,
      ← mul_assoc,← cpow_add _ _ (ofReal_ne_zero.mpr a.ne'),add_neg_cancel,cpow_zero,one_mul]
  exact Gamma_ne_zero_of_re_pos (by simp;linarith) (tendsto_nhds_unique tendsto_const_nhds q)

lemma no_first {z : ℂ} (hz : 0<z.re) {C : ℂ} (hc : C≠0) (x : ℂ) :
    ¬ Join.First (fun w => C*tone z 0 (-w.a)) x := by
  intro a
  have b := a.scale C⁻¹
  apply impossible hz (C⁻¹*x)
  apply reads_window b.earlier
  intro w _
  symm
  apply tendsto_nhds_unique (b.converges _ w.ha)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Join.closing,dite_eq_left (show w.a<0 ∧ t<0 from ⟨w.ha,ht⟩),
    Window.Split.restrictTo,inv_mul_cancel_left₀ hc]

lemma uncorrected {F : Cutoffs → ℂ} {z : ℂ} (hz : 0<z.re) {C y : ℂ} (hc : C≠0)
    (h : Join.First (fun w => F w + C*tone z 0 (-w.a)) y) (x : ℂ) :
    ¬ Join.First F x := by
  intro g
  apply no_first hz hc (y-x)
  apply (h.sub g).change
  intro w _
  ring

end MWZ.Pulse
