module
public import MWZ.ExchangeSurfaceExpand
/-! A residual homogeneous mode on a shared cutoff. Its integrated
coefficient has quadratic small-window growth and an explicit outgoing term
in the past. Both endpoint corrections have zero Abel value. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open Clock.Bulk.SK Clock.Bulk.SK.Initial
open MWZ.Spectrum (pos0)
variable {F A B : Wave} {M N : ℝ}

structure Primitive (F : Wave) (M : ℝ) : Prop where
  reg : ContinuousOn F (Iic 0)
  pos : 0 ≤ M
  size : ∀ T, 0≤T → ‖total F T‖ ≤ M*T^2*(1+T)

def window (F : Wave) (T b : ℝ) := total F T - total F (min T (-b))

lemma Primitive.window_bound (h : Primitive F M) {T b : ℝ} (ht : 0<T) (hb : b≤0) :
    ‖window F T b‖ ≤ (2*M*T^2)*(1+T) := by
  have p := le_min ht.le (neg_nonneg.mpr hb)
  have m := h.pos
  have l := min_le_left T (-b)
  have s : M*(min T (-b))^2*(1+min T (-b)) ≤ M*T^2*(1+T) := by gcongr
  apply (norm_sub_le _ _).trans
  apply (add_le_add (h.size _ ht.le) ((h.size _ p).trans s)).trans_eq
  ring

lemma Primitive.cont (h : Primitive F M) :
    ContinuousOn (fun p : ℝ × ℝ => window F p.1 p.2) (Ioi 0 ×ˢ Iic 0) := by
  have a := total_cont h.reg
  exact (a.comp (s:=Ioi 0 ×ˢ Iic 0) continuous_fst.continuousOn (fun x hx => (mem_Ioi.mp hx.1).le)).sub
    (a.comp (s:=Ioi 0 ×ˢ Iic 0) (continuous_fst.min continuous_snd.neg).continuousOn (fun x hx =>
      le_min (mem_Ioi.mp hx.1).le (neg_nonneg.mpr hx.2)))

structure Surface (A B : Wave) (N : ℝ) : Prop where
  pos : 0≤N
  cont : ContinuousOn A (Ioi 0)
  past : ∀ t, 0<t → ‖A t‖*t^2 ≤ N
  future : Tendsto B (𝓝[<] 0) (𝓝 0)
  bound : ∀ x, -1≤x → x<0 → ‖B x‖ ≤ N

def clip (B : Wave) (b : ℝ) := if b<0 then B (max (-1) b) else 0

def surf (F A B : Wave) (T b : ℝ) := window F T b * (A T + clip B b)

lemma mean_bounds (h : Primitive F M) (g : Surface A B N) :
    SurfaceBounds univ (fun _ => surf F A B) := by
  have n := g.pos
  have m := h.pos
  constructor
  · intro _ b hb
    exact (h.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun t => (t,b)) (Ioi 0) (Ioi 0 ×ˢ Iic 0) from fun _ ht =>
        ⟨ht,hb⟩)).mul (g.cont.add continuousOn_const)
  · refine ⟨8*M*N,by positivity,?_⟩
    intro _ _ t b ht hb
    have d : ‖clip B b‖ ≤ N := by
      unfold clip
      split
      · rename_i a
        exact g.bound _ (le_max_left _ _) (max_lt (by norm_num) a)
      simpa using n
    have i : t^2 ≤ 1+t^3 := by
      rcases le_total t 1 with j|j
      · linarith [pow_le_one₀ ht.le j (n:=2), show 0≤t^3 by positivity]
      linarith [pow_le_pow_right₀ j (by norm_num : (2:ℕ)≤3)]
    rw [surf,norm_mul,Initial.growth]
    apply (mul_le_mul (h.window_bound ht hb) ((norm_add_le _ _).trans
      (add_le_add le_rfl d)) (norm_nonneg _) (by positivity)).trans
    calc
      _ = 2*M*(1+t)*(‖A t‖*t^2+N*t^2) := by ring
      _ ≤ 2*M*(1+t)*(N+N*t^2) := by gcongr;exact g.past t ht
      _ = 2*M*N*(1+t+t^2+t^3) := by ring
      _ ≤ _ := by
        have j : t≤1+t^3 := by nlinarith [show 0≤t^3 by positivity]
        nlinarith [mul_le_mul_of_nonneg_left i (mul_nonneg m n),
          mul_le_mul_of_nonneg_left j (mul_nonneg m n),
          show 0≤M*N*t^3 by positivity,show 0≤M*N by positivity]
  intro t ht
  have y : Tendsto (fun u : ℝ => -u) pos0 (𝓝[<] 0) := by
    simpa only [neg_zero,pos0] using (tendsto_neg_nhdsGT (a:=(0:ℝ)))
  have z : Tendsto (fun u : ℝ => clip B (-u)) pos0 (𝓝 0) := by
    apply (g.future.comp y).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with u hu hu'
    simp [clip,mem_Ioi.mp hu,max_eq_right (neg_le_neg hu'.le)]
  have f : Tendsto (fun u : ℝ => (t,-u)) pos0 (𝓝[Ioi 0 ×ˢ Iic 0] (t,0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.prodMk_nhds (y.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu using ⟨ht,neg_nonpos.mpr (mem_Ioi.mp hu).le⟩
  have b := ((h.cont (t,0) ⟨ht,le_rfl⟩).tendsto.comp f).mul (z.const_add (A t))
  have e := b.const_sub (window F t 0 * (A t + 0))
  simpa only [Function.comp_def,surf,clip,lt_self_iff_false,ite_false,sub_self] using
    (e.comp (tendsto_fst (g:=𝓟 (univ : Set ℝ))))


lemma subtract {f : ℝ → Wave} (b : SurfaceBounds univ (fun _ => f))
    {H : Wave} (c : ContinuousOn H (Ioi 0)) (k : ℝ)
    (hk : 0≤k) (j : ∀ t, 0<t → ‖H t‖ ≤ Initial.growth k t) :
    SurfaceBounds univ (fun _ t y => f t y - H t) := by
  obtain ⟨C,g,w⟩ := b.growth_bound
  refine ⟨fun x y h => (b.cont x y h).sub c,⟨C+k,add_nonneg g hk,?_⟩,?_⟩
  · intro x hx t y ht hy
    apply (norm_sub_le _ _).trans
    apply (add_le_add (w x hx t y ht hy) (j t ht)).trans_eq
    simp only [Initial.growth,add_mul]
  intro t ht
  simp only [sub_sub_sub_cancel_right]
  exact b.limit t ht

theorem remove (h : Primitive F M) (g : Surface A B N) {H : Wave}
    (c : ContinuousOn H (Ioi 0)) (k : ℝ) (hk : 0≤k)
    (j : ∀ t, 0<t → ‖H t‖ ≤ Initial.growth k t)
    (d : Tendsto (fun t => total F t*A t - H t) atTop (𝓝 0))
    (zero : Reads (fun w => H (-w.a)) 0) :
    Reads (fun w => (∫ x in w.a..w.b, F x) * (A (-w.a) + B w.b)) 0 := by
  have z : Reads (fun w => (∫ x in w.a..w.b, F x) * (A (-w.a) + B w.b) - H (-w.a)) 0 := by
    refine zero_of_surface (subtract (mean_bounds h g) c k hk j) ?_ ?_
    · apply d.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have r : total F 0 = 0 := by simp [total]
      simp [surf,window,clip,min_eq_right ht.le,r]
    intro w hl hb
    have i {x y : ℝ} (hx : x≤0) (hy : y≤0) : IntervalIntegrable F volume x y :=
      (h.reg.mono (show uIcc x y ⊆ Iic 0 from fun _ ht => ht.2.trans (max_le hx hy))).intervalIntegrable
    have p := intervalIntegral.integral_add_adjacent_intervals
      (i w.ha.le w.hb.le) (i w.hb.le le_rfl)
    simp only [surf,window,total,clip,w.hb,ite_true,max_eq_right hb.le,
      min_eq_right (neg_le_neg hl),neg_neg,← p,add_sub_cancel_right]
  simpa only [Pi.add_apply,Pi.add_def,zero_add,sub_add_cancel] using z.add zero
end MWZ.ExchangeSurface
