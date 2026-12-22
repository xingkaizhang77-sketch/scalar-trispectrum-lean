module
public import MWZ.OrdersWindowOut
public import MWZ.OrdersWindowZero
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Spectrum (pos0)
open MWZ.Window MWZ.External

open MWZ.ExchangeSurface MWZ.ExchangeSurfaceMix Asymptotics
variable {F A B : Wave} {l : ℝ} {k Ω z C : ℂ}

lemma finish {M N : ℝ} (ha : AtZero A) (v : ∃ Z, Stable (fun c => ∫ t in c.a..c.b, F t) Z)
    (h : Primitive F M) (g : Surface A B N) {H : Wave}
    (c : ContinuousOn H (Ioi 0)) (k : ℝ) (hk : 0≤k)
    (j : ∀ t, 0<t → ‖H t‖ ≤ Initial.growth k t)
    (d : Tendsto (fun t => ExchangeSurface.total F t*A t - H t) atTop (𝓝 0))
    (zero : Reads (fun w => H (-w.a)) 0) :
    Stable (fun w => (∫ x in w.a..w.b, F x) * (A (-w.a) + B w.b)) 0 := by
  obtain ⟨V,st⟩ := v
  have b : AtZero H := by
    apply root c (K:=k*2)
    intro t ht
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (pow_le_one₀ ht.1.le ht.2))).trans
    exact (j _ ht.1).trans (mul_le_mul_of_nonneg_left
      (by linarith [pow_le_one₀ ht.1.le ht.2 (n:=3)]) hk)
  have a : AtZero (fun t => ExchangeSurface.total F t*A t - H t) := by
    let y := fun t => ExchangeSurface.total F t*A t
    have c₁ : ContinuousOn y (Ioi 0) := ((total_cont h.reg).mono Ioi_subset_Ici_self).mul ha.c
    have z : AtZero y := by
      apply root c₁ (K:=M*N*2)
      intro t ht
      apply (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (pow_le_one₀ ht.1.le ht.2))).trans
      have m := h.pos
      have n := g.pos
      unfold y
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (h.size t ht.1.le) (norm_nonneg (A t))).trans
      rw [show M*t^2*(1+t)*‖A t‖ = M*(‖A t‖*t^2)*(1+t) by ring]
      have nt := g.past _ ht.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left nt m) (by linarith [ht.2])
        (by linarith [ht.1]) (by positivity)
    exact ⟨c₁.sub c,by simpa only [Pi.sub_apply,mul_sub,y] using z.small.sub b.small⟩
  have l : Tendsto (fun x => ExchangeSurface.total F (-x)) future (𝓝 0) := by
    have s := (total_cont h.reg 0 le_rfl).tendsto.comp (neg_of_future.mono_right
      (nhdsWithin_mono _ Ioi_subset_Ici_self))
    simpa only [Function.comp_def,ExchangeSurface.total,neg_zero,intervalIntegral.integral_same] using s
  have u : Tendsto A atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).inv_tendsto_atTop.const_mul N)
    rw [mul_zero] at t
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ t
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Pi.inv_apply,←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (g.past _ hx)
  have i := (((a.ordinary d).add (b.stable zero)).sub ((ha.ordinary u).mul l)).add (st.mul g.future)
  simp only [zero_add,zero_mul,sub_zero] at i
  apply i.congr
  intro w _
  have r {x y : ℝ} (hx : x≤0) (hy : y≤0) : IntervalIntegrable F volume x y :=
    (h.reg.mono (show uIcc x y ⊆ Iic 0 from fun _ ht => ht.2.trans (max_le hx hy))).intervalIntegrable
  have q := intervalIntegral.integral_add_adjacent_intervals
    (r w.ha.le w.hb.le) (r w.hb.le le_rfl)
  simp only [ExchangeSurface.total,neg_neg,←q]
  ring

lemma product_removal (h : ContinuousOn F (Iic 0))
    (b : ∃ M : ℝ, 0≤M ∧ ∀ T, 0≤T → ‖ExchangeSurface.total F T‖ ≤ M*T^2*(1+T))
    (g : Early l Ω A) (u : Late B) (q : AtZero A) (V : ∃ X, Stable (fun c => ∫ t in c.a..c.b, F t) X) (hk : k.re=0) (ho : Ω.re=0) (hn : k-Ω≠0)
    (hz : z.re≤3/2 ∨ z.re=5/2)
    (e : (fun T => ExchangeSurface.total F T - top z k C T) =O[atTop] fun T : ℝ => T*Real.sqrt T) :
    Stable (fun w => (∫ x in w.a..w.b, F x) * (A (-w.a) + B w.b)) 0 := by
  obtain ⟨Z,K,hZ,v⟩ := expand_top hk hz e
  obtain ⟨D,d⟩ := g.leading
  let L := -2 + ix l
  have j : top Z k K =O[atTop] fun T : ℝ => T^2*Real.sqrt T := by
    apply IsBigO.of_bound ‖K‖
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [top_size _ hk _ ht,hZ,Real.norm_eq_abs,abs_of_pos (by positivity),
      show (5:ℝ)/2=(2:ℕ)+1/2 by norm_num,Real.rpow_add ht,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  have f := ((v.mul (initial_rate g)).trans_tendsto half_rate.1).add
    ((j.mul d).trans_tendsto half_rate.2)
  rw [zero_add] at f
  obtain ⟨M,m,y⟩ := b
  obtain ⟨N,n⟩ := g.bound
  obtain ⟨R,r⟩ := u.bound
  have a : Surface A B (max 0 (max N R)) :=
    ⟨le_max_left _ _,g.cont,fun t ht => (n t ht).trans
      ((le_max_left _ _).trans (le_max_right _ _)),u.tends,
      fun t _ ht => (r t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hl : (Z+L).re = 1/2 := by simp [L,ix,hZ];norm_num
  obtain ⟨c,grow,read⟩ := top_half hl (show (k-Ω).re=0 by simp [hk,ho]) hn (K*D)
  apply finish q V (show Primitive F M from ⟨h,m,y⟩) a c _ (norm_nonneg _) grow _ read
  apply f.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [top,L,cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
    show -((k-Ω)*t) = -(k*t)+Ω*t by ring,Complex.exp_add]
  ring

theorem term {r m s : ℝ} {u du : Wave} {w : ℂ}
    (hz : 1/2≤z.re) (hx : z.re≤3/2 ∨ z.re=5/2) (hw : w.re=0)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) (hr : 0<r)
    (hs : s^2=1) (hn : w+freq r s ≠ 0) (hn' : w-freq r s ≠ 0)
    (g : Early l (2 * freq r s) A) (y : Late B) (q : AtZero A) :
    Stable (fun c => (∫ x in c.a..c.b, out z w u x) * (A (-c.a) + B c.b)) 0 := by
  have hy : z.re≤5/2 := by rcases hx with b|b <;> linarith
  obtain ⟨C,e⟩ := expansion hz hy hw hu bd hm hr hs hn
  have h := out_cont hz hw hu bd hm
  have k : (w+freq r s).re=0 := by simp [freq,hw]
  have b := total_size h k hy e (wave_small hz hw hu bd hm)
  refine product_removal h b g y q (damped hz hy hw hu bd hm hs hn hn') k (by simp [freq]) ?_ hx e
  rwa [show w + freq r s - 2 * freq r s = w - freq r s by ring]

end MWZ.Orders.Windowed
