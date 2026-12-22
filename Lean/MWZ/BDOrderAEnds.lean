module
public import MWZ.BDOrderAProjection

/-! Closing the contour after removing the auxiliary damping in the
full-minus-reference difference. A uniform shell bound identifies this
boundary value with the prescribed real finite part. No individual
undamped full integral at the future boundary is assumed to converge. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum MWZ.Pure MWZ.GeneralDiff
open MWZ.ExchangeDiff (surface closing costBound cost_nonneg tailCost extend_bound)
set_option maxHeartbeats 1000000

variable {d D θ s : ℝ} {K : Mom} {p : Model}
  (hd : 0<d) (hD : 0<D) (cfg : Config d D K)
  (hs : 0<s) (sm : s≤d/4) (small : s≤1)
  (late : Tendsto (GeneralDiff.late p K s) pos0 (𝓝 (GeneralDiff.value p K s)))
include hd hD cfg hs sm small late

lemma close_zero :
    Tendsto (R p K s 0) pos0 (𝓝 (GeneralDiff.value p K s)) := by
  let M : ℕ := 192*12+1
  obtain ⟨A,a,h⟩ := GeneralReal.estimate p hd hD
  obtain ⟨B,b,j⟩ := surface_bound p hd hD M
  obtain ⟨T,t,n⟩ := surface_bound p hd hD 1
  let C := costBound M (A*2^23) B
  have c : 0≤C := cost_nonneg _ (by positivity) b
  have z : (0:ℝ)<1/192 := by norm_num
  have f := fun x hx lx => R_zero (n K cfg s hs sm x hx lx) t
  have l : Tendsto (fun x : ℝ => tailCost C (1/192)*x^((1:ℝ)/192)) pos0 (𝓝 0) := by
    have u : Continuous (fun x : ℝ => tailCost C (1/192)*x^((1:ℝ)/192)) := by fun_prop
    simpa [Real.zero_rpow z.ne'] using
      u.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ l
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  apply le_of_tendsto (((f x hx.1 hx.2.le).sub late).norm)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with e he
  have g : Tendsto (R p K s e) pos0 (𝓝 (GeneralDiff.late p K s e)) := by
    have r := (h K cfg.1 s hs e he.1 (by linarith [he.2])).ends
    apply r.congr (fun y => ?_)
    rw [R,ite_eq_right he.1.ne']
    rfl
  have bound : ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖R p K s e x - R p K s e y‖ ≤ C*x^((1:ℝ)/192) :=
    fun _ _ hy hyx hxy lx => closing_gap (M:=M) rfl a b hs small
      (h K cfg.1 s hs) (j _ cfg s hs sm) f he.1.le he.2.le hy hyx hxy lx
  apply le_of_tendsto (g.const_sub (R p K s e x)).norm
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy using
    extend_bound c z bound x y hy.1 hy.2.le hx.2.le

def residual (p : Model) (K : Mom) (θ s x : ℝ) :=
  full (surface x) p K θ s 0 - anchor (surface x) p K s

theorem close (hθ : Allowed θ θ) :
    Tendsto (residual p K θ s) pos0 (𝓝 (GeneralDiff.value p K s)) := by
  apply (close_zero hd hD cfg hs sm small late).congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx using
    (same_surface hθ hd hD cfg hs sm p hx.1 hx.2.le).symm

end MWZ.BDOrderA
