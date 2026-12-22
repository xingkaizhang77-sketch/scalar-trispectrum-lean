module
public import MWZ.GeneralDiffSurface
/-! Removal of the past endpoint, then the closing endpoint, then the
common real damping, all at fixed nonzero soft momentum. The residual
tends to zero on arbitrary conserved paths through the hard band. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.Window MWZ.Spectrum MWZ.ExchangeDiff


theorem ready (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D) (X : ℝ → Mom)
    (cfg : ∀ᶠ s in pos0, Config d D (X s)) :
    (∀ᶠ s in pos0,
      (∀ᶠ e in pos0,
        (∀ x, 0<x → Tendsto (fun y => Sample.error p (X s) s e 0 (Sector.clip (surface x) y))
          atBot (𝓝 (remainder (surface x) p (X s) s e))) ∧
        Tendsto (fun x => remainder (surface x) p (X s) s e) pos0 (𝓝 (late p (X s) s e))) ∧
      Tendsto (late p (X s) s) pos0 (𝓝 (value p (X s) s))) ∧
    Tendsto (fun s => value p (X s) s) pos0 (𝓝 0) := by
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
  obtain ⟨u,z⟩ := uniform_end (F:=U) c (by norm_num : (0:ℝ)<1/192)
    (data.mono fun _ v => v.2 0 le_rfl (by norm_num)) (zero_soft p hd hD X cfg)
  have endAt : ∀ᶠ s in pos0, Tendsto (late p (X s) s) pos0 (𝓝 (limUnder pos0 (U s))) := by
    filter_upwards [data,u] with s f g
    have q := (retract (R p (X s) s) _ c (by norm_num : (0:ℝ)<1/192) g f.2 f.1).2
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [show R p (X s) s e = (fun x => remainder (surface x) p (X s) s e) from      funext fun x => by rw [R,ite_eq_right (mem_Ioi.mp he).ne']]
    rfl
  refine ⟨?_,z.congr' (endAt.mono (fun _ l => l.limUnder_eq.symm))⟩
  filter_upwards [endAt,cfg,self_mem_nhdsWithin] with s l g hs
  refine ⟨?_,by rw [value,l.limUnder_eq];exact l⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  have v := h _ g.1 s hs e he.1 he.2.le
  exact ⟨fun _ _ => v.past _,v.ends⟩

end MWZ.GeneralDiff
