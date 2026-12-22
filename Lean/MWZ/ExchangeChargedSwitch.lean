module
public import MWZ.ExchangeChargedLimit
/-! Removal of the inner BD switch in the primitive. The extra
linear weight is retained until its own moment has a finite limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.Spectrum
variable {k D z w : ℂ} {U V : Wave} {x C : ℝ}
 (g : Growth U (3/2) C) (h : Free k D U V) (hx : x≤ -1) (hz : z.re = -2)
 (hw : w.re=0) (hk : k^2+w^2≠0)

include g h hx hz hw hk in
lemma switch (n : ℕ) : Tendsto (fun e : ℝ => past n z (↑e+w) U x) pos0
    (𝓝 (value k D z w U V x n)) := by
  have e : Tendsto (fun t : ℝ => (t:ℂ)+w) pos0 (𝓝 w) := by
    simpa only [ofReal_zero,zero_add] using (((continuous_ofReal.tendsto 0).add_const w).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0)))
  have m : ∀ᶠ t : ℝ in pos0, 0<((t:ℂ)+w).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [hw] using mem_Ioi.mp ht
  have a (l : ℕ) (hl : l≤1) :
      Tendsto (fun t : ℝ => past l z (↑t+w) U x) pos0 (𝓝 (past l z w U x)) :=
    base_limit (u:=fun _ => U) hx hz hl (.of_forall fun _ => g)
      (m.mono fun _ h => h.le) e (fun _ _ => tendsto_const_nhds)
  induction n using Nat.twoStepInduction with
  | zero => exact a 0 (by decide)
  | one => exact a 1 (by decide)
  | more n t b =>
    have f : Tendsto (fun t : ℝ => flux n z (↑t+w) U V x) pos0 (𝓝 (flux n z w U V x)) := by
      simp only [ExchangeAbel.flux,pw]
      exact ((((e.mul_const _).cexp.const_mul _).mul (tendsto_const_nhds.sub
        ((((e.mul_const _).const_add _).mul_const _).div_const _))).div_const _)
    have k₀ := (e.pow 2).const_add (k^2)
    rw [value]
    apply (((f.neg.sub (t.const_mul _)).sub ((e.const_mul 2 |>.mul_const _).mul b)).div k₀ hk).congr'
    filter_upwards [m,k₀.eventually (isOpen_ne.mem_nhds hk)] with y hy hn
    rw [Pi.div_apply,div_eq_iff (show k^2+((y:ℂ)+w)^2 ≠ 0 from hn)]
    have r := recurrence (z:=z) n g h hy hx
    unfold mid at r
    linear_combination r

def weighted (U F : Wave) (x e : ℝ) :=
  ∫ t in Iic x, damping e |t| * density U F t

lemma monomial_switch (n : ℕ) (t e : ℝ) (ht : t<0) :
    damping e |t| * density U (pw n z w) t =
      entry n z (↑e+w) U t - e * entry (n+1) z (↑e+w) U t := by
  simp only [damping,density,entry,pw,abs_of_neg ht,ofReal_neg,neg_mul_neg,
    pow_succ,add_mul,exp_add]
  ring

include g hx hw in
lemma mono_int (n : ℕ) (z : ℂ) {e : ℝ} (he : 0<e) :
    IntegrableOn (fun t => damping e |t| * density U (pw n z w) t) (Iic x) := by
  have j : 0<((e:ℂ)+w).re := by simpa [hw] using he
  apply (((g.integrable n z j).sub ((g.integrable (n+1) z j).const_mul (e:ℂ))).mono_set
    (Iic_subset_Iic.mpr hx)).congr
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  exact (monomial_switch n t e (neg ((mem_Iic.mp ht).trans hx))).symm

include g h hx hz hw hk in
lemma weighted_switch (n : ℕ) :
    Tendsto (weighted U (pw n z w) x) pos0 (𝓝 (value k D z w U V x n)) := by
  have d : Tendsto (fun e : ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have a := switch g h hx hz hw hk
  have b := (a n).sub (d.mul (a (n+1)))
  rw [zero_mul,sub_zero] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have j : 0<((e:ℂ)+w).re := by simpa [hw] using mem_Ioi.mp he
  have i (l : ℕ) := (g.integrable l z j).mono_set (Iic_subset_Iic.mpr hx)
  rw [weighted,past,past,← integral_const_mul,← integral_sub (i n) ((i (n+1)).const_mul (e:ℂ))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  exact (monomial_switch n t e (neg ((mem_Iic.mp ht).trans hx))).symm

end MWZ.ExchangeCharged
