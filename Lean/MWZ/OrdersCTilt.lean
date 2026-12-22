module
public import MWZ.OrdersCSlit
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Slit
open MWZ.Spectrum (pos0)
open Clock.BD Clock.BD.Schlafli
open MWZ.Orders.Sector (tilt_limit bound_M)
variable {k l m e P : ℝ} {j z : ℂ}

lemma past_length (hp : 0<P) :
    Tendsto (fun T : ℝ => T/P) atTop atTop := by
  simpa [div_eq_mul_inv] using (tendsto_id (x:=atTop)).atTop_mul_const (inv_pos.mpr hp)
lemma final_length (hp : 0<P) :
    Tendsto (fun b : ℝ => (-b)/P) future pos0 := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (neg_of_future.mono_right nhdsWithin_le_nhds).div_const P
  filter_upwards [self_mem_nhdsWithin] with b hb using div_pos (neg_pos.mpr hb) hp

lemma tiny {W : Wave} (hp : 0<P) (w : IntervalIntegrable W volume 0 1) :
    Tendsto (fun b : ℝ => ∫ x in (0:ℝ)..(-b/P), W x) future (𝓝 0) := by
  have h := (intervalIntegral.continuousWithinAt_primitive (b₀:=0) (b₁:=0) (b₂:=1)
    (a:=0) (μ:=volume) (f:=W) (measure_singleton 0) (by simpa using w)).tendsto
  rw [intervalIntegral.integral_same] at h
  exact (h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))).comp (final_length hp)

def dotField (l m P : ℝ) (j : ℂ) : Field := fun e w =>
  ∫ x in -w.2/P..-w.1/P, BD.Window.dot l m (tilt j e) x

theorem dot_read (l : ℝ) (hm : m ≠ 0) (hp : 0<P) (hj : InIn.branch j) :
    Proven (dotField l m P j) (j^(-BD.a l)*BD.moment (BD.a l+2) m) := by
  have a (e : ℝ) (he : 0<e) : 0<(tilt j e).re := by simpa [tilt,(Axis.side hj).1] using he
  have i (e : ℝ) (he : 0<e) {b : ℝ} (hb : 0<b) :
      IntervalIntegrable (BD.Window.dot l m (tilt j e)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      ((BD.Window.dot_integrable l m (a e he)).mono_set Ioc_subset_Ioi_self)
  have q : Tendsto (fun e => dotTime l m (tilt j e)) pos0 (𝓝 (j^(-BD.a l)*BD.moment (BD.a l+2) m)) := by
    apply (((tilt_limit j).cpow tendsto_const_nhds (Axis.side hj).2).mul_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with e he using (BD.shifted l m (a e he)).symm
  have u := earlier (f:=fun e T => ∫ x in (0:ℝ)..T/P, BD.Window.dot l m (tilt j e) x)
    (fun e he => intervalIntegral_tendsto_integral_Ioi _ (BD.Window.dot_integrable l m (a e he))
      (past_length hp)) q
  have v := Timed (f:=fun e b => ∫ x in (0:ℝ)..(-b/P), BD.Window.dot l m (tilt j e) x)
    (g:=fun _ => 0) (fun e he => tiny hp (i e he one_pos)) tendsto_const_nhds
    (fun b hb => (on_edge l hm hj (div_pos (neg_pos.mpr hb) hp)).1)
    (tiny hp (on_edge l hm hj one_pos).2)
  have t := u.sub v
  rw [sub_zero] at t
  apply t.congr
  intro e he T b ht _ hb
  have p₀ := i e he (div_pos (neg_pos.mpr hb) hp)
  have p₁ := i e he (div_pos (neg_pos.mpr (ht.trans neg_one_lt_zero)) hp)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals p₀ (p₀.symm.trans p₁)).symm

theorem split_lower (l : ℝ) (hm : m≠0) (hp : 0<P) (hj : InIn.branch j) :
    ∃ A, Proven (fun e w => BD.Window.lower l m (tilt j e) (-w.2/P) (-w.1/P)) A := by
  have h := dot_read l hm hp hj
  have v : Proven (fun e w => BD.Window.flux (BD.a l) m (tilt j e) (-w.1/P)) 0 := by
    apply earlier (f:=fun e T => BD.Window.flux (BD.a l) m (tilt j e) (T/P))
      (g:=fun _ => 0) _ tendsto_const_nhds
    exact fun e he => (BD.Window.flux_decay (BD.a l) m
      (show 0<(tilt j e).re by simpa [tilt,(Axis.side hj).1] using he)).comp (past_length hp)
  refine ⟨_,(((h.scale (2*BD.a l+3)).add v).scale (BD.denom (BD.a l) m)⁻¹).congr ?_⟩
  intro e he T b ht h₁ h₂
  have z := BD.Window.part_eq l hm (show 0<(tilt j e).re by simpa [tilt,(Axis.side hj).1] using he)
    (div_pos (neg_pos.mpr h₂) hp) (div_le_div_of_nonneg_right
      (neg_le_neg (ht.trans h₁).le) hp.le)
  simp only [BD.Window.lower,dotField]
  unfold BD.Window.part at z
  linear_combination -z

end MWZ.Orders.Slit
