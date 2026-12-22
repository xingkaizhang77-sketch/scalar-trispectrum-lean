module
public import MWZ.ExchangePast

/-! A bound on each factor-of-two interval extends to the entire late
tail. The convergence rate depends only on the local bound, so that a
fixed-time soft limit still determines the limit after closing the contour. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Spectrum

def tailCost (C a : ℝ) := C / (1-(1/2:ℝ)^a)

lemma extend_bound {f : ℝ → ℂ} {C a : ℝ} (hc : 0≤C) (ha : 0<a)
    (bound : ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 → ‖f x - f y‖ ≤ C*x^a)
    (x y : ℝ) (hy : 0<y) (h : y≤x) (hx : x≤1) :
    ‖f x - f y‖ ≤ tailCost C a*x^a := by
  let D := tailCost C a
  have e := Real.rpow_lt_one (x := (1/2:ℝ)) (by norm_num) (by norm_num) ha
  have p : 0 < 1-(1/2:ℝ)^a := sub_pos.mpr e
  have n : 0≤D := div_nonneg hc p.le
  have m : C + D*(1/2:ℝ)^a = D := by
    have z : D*(1-(1/2:ℝ)^a) = C := div_mul_cancel₀ _ p.ne'
    linarith
  have d : C≤D := by
    rw [← m]
    exact le_add_of_nonneg_right (by positivity)
  have aux (k : ℕ) : ∀ t : ℝ, y≤t → t≤1 → t≤2^k*y → ‖f t - f y‖ ≤ D*t^a := by
    induction k with
    | zero =>
        intro t yt ht q
        rw [pow_zero,one_mul] at q
        rw [le_antisymm q yt,sub_self,norm_zero]
        positivity
    | succ k ih =>
        intro t yt ht q
        have tp := hy.trans_le yt
        rcases le_or_gt t (2*y) with b|b
        · exact (bound t y hy yt b ht).trans (mul_le_mul_of_nonneg_right d (by positivity))
        have A := bound t (t/2) (half_pos tp) (half_le_self tp.le) (by linarith) ht
        rw [pow_succ] at q
        have B := ih (t/2) (by linarith) (by linarith) (by linarith)
        rw [show f t - f y = (f t - f (t/2)) + (f (t/2) - f y) by abel]
        apply (norm_add_le _ _).trans
        apply (add_le_add A B).trans_eq
        rw [show t/2 = 1/2*t by ring,Real.mul_rpow (by norm_num) tp.le,← mul_assoc,
          ← add_mul,m]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (x/y) (by norm_num : (1:ℝ)<2)
  exact aux j x h hx ((div_lt_iff₀ hy).mp hj).le

theorem uniform_end {F : ℝ → ℝ → ℂ} {C a : ℝ} (hc : 0 ≤ C) (ha : 0<a)
    (bound : ∀ᶠ s in Spectrum.pos0, ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖F s x - F s y‖ ≤ C*x^a)
    (fixed : ∀ x : ℝ, 0<x → x≤1 → Tendsto (fun s => F s x) Spectrum.pos0 (𝓝 0)) :
    (∀ᶠ s in Spectrum.pos0, Tendsto (F s) Spectrum.pos0
      (𝓝 (limUnder Spectrum.pos0 (F s)))) ∧
    Tendsto (fun s => limUnder Spectrum.pos0 (F s)) Spectrum.pos0 (𝓝 0) := by
  let D := tailCost C a
  have small : Tendsto (fun x : ℝ => D*x^a) pos0 (𝓝 0) := by
    have c : Continuous (fun x : ℝ => D*x^a) := by fun_prop (disch := exact ha.le)
    simpa [Real.zero_rpow ha.ne'] using
      c.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have close : ∀ᶠ s in pos0, Tendsto (F s) pos0 (𝓝 (limUnder pos0 (F s))) := by
    filter_upwards [bound] with s b
    have c : Cauchy (map (F s) pos0) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
      let T := {x : ℝ | (0<x ∧ x≤1) ∧ D*x^a < ε}
      have t : T ∈ pos0 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos,small.eventually (gt_mem_nhds hε)]
          with x hx h using ⟨⟨hx.1,hx.2.le⟩,h⟩
      refine ⟨F s '' T,image_mem_map t,?_⟩
      rintro _ ⟨x,⟨⟨px,lx⟩,sx⟩,rfl⟩ _ ⟨y,⟨⟨py,ly⟩,sy⟩,rfl⟩
      rw [dist_eq_norm]
      rcases le_total y x with q|q
      · exact (extend_bound hc ha b x y py q lx).trans_lt sx
      rw [norm_sub_rev]
      exact (extend_bound hc ha b y x px q ly).trans_lt sy
    obtain ⟨z,hz⟩ := cauchy_map_iff_exists_tendsto.mp c
    rw [hz.limUnder_eq]
    exact hz
  refine ⟨close,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨x,⟨px,lx⟩,sx⟩ := ((show ∀ᶠ x in pos0, x∈Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT one_pos).and (small.eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [bound,close,Metric.tendsto_nhds.mp (fixed x px lx.le)
    (ε/2) (half_pos hε)] with s b t z
  have h : ‖F s x - limUnder pos0 (F s)‖ ≤ D*x^a := by
    apply le_of_tendsto (t.const_sub (F s x)).norm
    filter_upwards [Ioo_mem_nhdsGT px] with y u using extend_bound hc ha b x y u.1 u.2.le lx.le
  have d : dist (limUnder pos0 (F s)) (F s x) < ε/2 := by
    rw [dist_comm,dist_eq_norm]
    exact h.trans_lt sx
  exact (dist_triangle _ (F s x) _).trans_lt (by linarith)

end MWZ.ExchangeDiff
