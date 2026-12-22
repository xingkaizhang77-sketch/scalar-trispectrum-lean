module
public import MWZ.OrdersTwo
public import MWZ.GeneralDiffEnds

/-! The full 98-term difference. The past-then-switch estimate
is applied with a strictly positive closing cutoff. -/
open Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Window MWZ.Spectrum
lemma neg_of_future : Tendsto (fun r : ℝ => -r) future pos0 := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ((tendsto_id (x:=future)).mono_right nhdsWithin_le_nhds).neg,
    negTop.mono fun _ hr => neg_pos.mpr (mem_Iio.mp hr)⟩

lemma residual_late {W : Cutoffs → ℂ} {C : ℝ} (h : ExchangeReal.Controlled C W)
    (T : ℝ) : Tendsto (fun r => Tilt.sampled W (T,r)) future
      (𝓝 (late (Tilt.sampled W) T)) := by
  let f := fun r => Tilt.sampled W (T,r)
  have a : Tendsto (fun r => C*(-r)^((1:ℝ)/8)) future (𝓝 0) := by
    have l : Continuous (fun x : ℝ => C*x^((1:ℝ)/8)) := by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow,Function.comp_def] using
      (l.continuousAt (x:=0)).tendsto.comp (neg_of_future.mono_right nhdsWithin_le_nhds)
  have c : Cauchy (map f future) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    let S := {r : ℝ | r ∈ Ioo (-1:ℝ) 0 ∧ C*(-r)^((1:ℝ)/8)<ε}
    have j : S ∈ future :=
      inter_mem (Ioo_mem_nhdsLT neg_one_lt_zero) (a.eventually (gt_mem_nhds he))
    refine ⟨f '' S,image_mem_map j,?_⟩
    rintro _ ⟨x,⟨hx,ax⟩,rfl⟩ _ ⟨y,⟨hy,ay⟩,rfl⟩
    rw [dist_eq_norm]
    rcases le_total x y with e|e
    · simpa [f] using (h.finite (-x) (-y) (neg_pos.mpr hy.2) (neg_le_neg e)
        (by linarith [hx.1]) T).trans_lt ax
    rw [norm_sub_rev]
    simpa [f] using (h.finite (-y) (-x) (neg_pos.mpr hx.2) (neg_le_neg e)
      (by linarith [hy.1]) T).trans_lt ay
  obtain ⟨z,v⟩ := cauchy_map_iff_exists_tendsto.mp c
  rw [late,v.limUnder_eq]
  exact v

end MWZ.Orders
namespace MWZ.GeneralDiff
open MWZ.Window MWZ.Spectrum MWZ.ExchangeDiff
def difference (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun e => Tilt.sampled (Sample.error p K s e 0)

theorem ordered (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D) (X : ℝ → Mom)
    (cfg : ∀ᶠ s in pos0, Config d D (X s)) :
    ∀ᶠ s in pos0, Orders.Proven (difference p (X s) s) (value p (X s) s) := by
  let M : ℕ := 192*12+1
  obtain ⟨A,a,h⟩ := GeneralReal.estimate p hd hD
  obtain ⟨B,b,j⟩ := surface_bound p hd hD M
  obtain ⟨T,t,n⟩ := surface_bound p hd hD 1
  let C := costBound M (A*2^23) B
  have c : 0≤C := cost_nonneg _ (by positivity) b
  let U := fun s => R p (X s) s 0
  have data : ∀ᶠ s in pos0,
      (∀ x : ℝ, 0<x → x≤1 → Tendsto (fun e => R p (X s) s e x) pos0 (𝓝 (U s x))) ∧
      (∀ e, 0≤e → e≤1/2 → ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
        ‖R p (X s) s e x - R p (X s) s e y‖ ≤ C*x^((1:ℝ)/192)) := by
    filter_upwards [cfg,Ioo_mem_nhdsGT (by positivity : 0<d/4),Ioo_mem_nhdsGT one_pos]
      with s g hs l
    have f := fun x hx lx => R_zero (n _ g s hs.1 hs.2.le x hx lx) t
    exact ⟨f,fun _ he le _ _ hy hyx hxy hx => closing_gap (M:=M) rfl a b hs.1 l.2.le
      (h _ g.1 s hs.1) (j _ g s hs.1 hs.2.le) f he le hy hyx hxy hx⟩
  obtain ⟨u,_⟩ := uniform_end (F:=U) c (by norm_num : (0:ℝ)<1/192)
    (data.mono fun _ v => v.2 0 le_rfl (by norm_num)) (zero_soft p hd hD X cfg)
  have endAt : ∀ᶠ s in pos0, Tendsto (late p (X s) s) pos0 (𝓝 (limUnder pos0 (U s))) := by
    filter_upwards [data,u] with s f g
    have q := (retract (R p (X s) s) _ c (by norm_num : (0:ℝ)<1/192) g f.2 f.1).2
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [show R p (X s) s e = (fun x => remainder (surface x) p (X s) s e) from      funext fun x => by rw [R,ite_eq_right (mem_Ioi.mp he).ne']]
    rfl

  obtain ⟨_,_,b⟩ := GeneralReal.uniform p hd hD
  filter_upwards [endAt,u,cfg,data,self_mem_nhdsWithin] with s v w g bnd hs
  have m {e r : ℝ} (he : e ∈ Ioo (0:ℝ) 1) (hr : r<0) :
      Tendsto (fun T => difference p (X s) s e (T,r)) atBot
        (𝓝 (remainder (surface (-r)) p (X s) s e)) := by
    apply ((h _ g.1 s (mem_Ioi.mp hs) e he.1 he.2.le).past (surface (-r))).congr'
    filter_upwards [eventually_le_atBot r] with T hT
    rw [difference,Tilt.sampled,dite_eq_left ⟨hT.trans_lt hr,hr⟩]
    simp only [Sector.clip,closing (neg_pos.mpr hr),neg_neg,min_eq_left hT]
  rw [value,v.limUnder_eq]
  refine Orders.prove (g:=late p (X s) s) ?_ v ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    have y : Sample.error p (X s) s e 0 = Tilt.error p (X s) s e := by
      funext l
      rw [Sample.error,Sample.same,Sample.same,Tilt.error]
    refine ⟨(h _ g.1 s (mem_Ioi.mp hs) e he.1 he.2.le).simultaneous,?_,?_⟩
    · filter_upwards [Orders.negTop] with r hr
      rw [Orders.past,(m he hr).limUnder_eq]
      exact m he hr
    have l := (b _ he.1 he.2.le s hs _ g.1).strip
    rw [← y] at l
    exact .of_forall (Orders.residual_late l)
  · refine ⟨_,w.comp Orders.neg_of_future,?_⟩
    filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with r hr
    apply (bnd.1 (-r) (neg_pos.mpr hr.2) (by linarith [hr.1])).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    rw [Orders.past,(m he hr.2).limUnder_eq,R,ite_eq_right he.1.ne']
  filter_upwards [Orders.negTop] with r hr
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  rw [Orders.past,(m he hr).limUnder_eq]
  exact m he hr

end MWZ.GeneralDiff
