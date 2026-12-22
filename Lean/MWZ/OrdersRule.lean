module
public import MWZ.OrdersTail

open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

variable {W : ℝ → Wave} {C l : Wave} {L : ℂ}

theorem Test.of_corrected {R : Wave}
    (d : ∀ e t : ℝ, t<0 → W e t = damping e (-t)*W 0 t)
    (a : ∀ e : ℝ, 0<e → IntegrableOn (fun t => W e t + R t) (Iio 0))
    (m : Local R) : Test W := by
  have v (e : ℝ) (he : 0<e) := local_of (a e he)
  refine ⟨d,fun e he T r ht hr => ?_,?_⟩
  · simpa only [add_sub_cancel_right] using (v e he T r ht hr).sub (m T r ht hr)
  · have i := (a _ one_pos).sub (a 2 (by norm_num))
    rw [show ((fun t => W 1 t + R t) - fun t => W 2 t + R t) =
      (fun t => W 1 t-W 2 t) by funext t; simp] at i
    exact
      (IntegrableOn.mono_set i (Ioo_subset_Iio_self (a:=(-1:ℝ))))

theorem Test.of_integrable (d : ∀ e t : ℝ, t<0 → W e t = damping e (-t)*W 0 t)
    (a : ∀ e : ℝ, 0<e → IntegrableOn (W e) (Iio 0)) : Test W :=
  ⟨d,fun e he => local_of (a e he),IntegrableOn.mono_set
    ((a 1 one_pos).sub (a 2 (by norm_num))) Ioo_subset_Iio_self⟩

theorem switched (h : Test W) (j : ∀ e, 0<e →
    Tendsto (integral (W e) C) Tilt.ends (𝓝 (l e))) (z : Tendsto l pos0 (𝓝 L)) :
    Proven (fun e => integral (W e) C) L := by
  let U := fun e => integral (W e) C
  have a (e : ℝ) (he : 0<e) := integral_ends (h.localInt e he) (j e he)
  have b {e r : ℝ} (he : e ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (-1:ℝ) 0) :
      past (U e) r = past (U 1) r + (l e-l 1) - tail W e r := by
    have l₁ := ((a e he.1).1 r hr.2).comp (tendsto_fst (g:=future))
    have l₂ := ((a 1 one_pos).1 r hr.2).comp (tendsto_fst (g:=future))
    have w := ((l₂.add ((j e he.1).sub (j 1 one_pos))).sub
      (tendsto_const_nhds (x:=tail W e r))).add ((h.shrink he.1.le he.2.le).comp tendsto_snd)
    rw [add_zero] at w
    apply tendsto_nhds_unique l₁
    apply w.congr'
    filter_upwards [Tilt.allowed_ends, (show Tendsto Prod.snd Tilt.ends future from tendsto_snd).eventually
      (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with d hd hd'
    have g (u : ℝ) (hu : 0<u) := intervalIntegral.integral_add_adjacent_intervals
      (h.localInt u hu d.1 r hd.1 hr.2) (h.localInt u hu r d.2 hr.2 hd.2)
    have i : IntervalIntegrable (Change W e) volume r d.2 :=
      (h.localInt e he.1 r d.2 hr.2 hd.2).sub (h.localInt 1 one_pos r d.2 hr.2 hd.2)
    have m := intervalIntegral.integral_add_adjacent_intervals i (h.int he.1.le he.2.le hd')
    have y : (∫ t in r..d.2, Change W e t) =
        (∫ t in r..d.2, W e t) - (∫ t in r..d.2, W 1 t) :=
      intervalIntegral.integral_sub (h.localInt e he.1 r d.2 hr.2 hd.2)
        (h.localInt 1 one_pos r d.2 hr.2 hd.2)
    simp only [Function.comp_apply,integral,tail]
    rw [←g e he.1,←g 1 one_pos,←m,y]
    abel
  refine prove (g:=l) (Eventually.mono self_mem_nhdsWithin fun e he => (a e he).2) z ?_ ?_
  · have t := (((a 1 one_pos).2.toLate.add_const (L-l 1)).sub (h.shrink le_rfl zero_le_one))
    rw [add_sub_cancel,sub_zero] at t
    refine ⟨_,t,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with r hr
    apply ((tendsto_const_nhds.add (z.sub_const (l 1))).sub (h.release hr)).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he using (b he hr).symm
  filter_upwards [negTop] with r hr
  filter_upwards [self_mem_nhdsWithin] with e he using (a e he).1 r hr

theorem ordinary
    (d : ∀ e t : ℝ, t<0 → W e t = damping e (-t)*W 0 t)
    (a : ∀ e : ℝ, 0<e → IntegrableOn (W e) (Iio 0))
    (z : Tendsto (fun e => ∫ t in Iio (0:ℝ), W e t) pos0 (𝓝 L)) :
    Proven (fun e w => ∫ t in w.1..w.2, W e t) L := by
  have eq (e) : integral (W e) (fun _ => 0) = (fun w => ∫ t in w.1..w.2, W e t) := by
    funext w; simp [integral]
  have t := switched (C:=fun _ => 0) (Test.of_integrable d a)
    (fun e he => by rw [eq]; exact ExchangeDirect.release_on (a e he)) z
  simp_rw [eq] at t
  exact t

end MWZ.Orders
