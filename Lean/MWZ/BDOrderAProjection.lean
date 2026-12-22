module
public import MWZ.BDOrderAFixed
/-! An independent contour check of the reference term at fixed common
closing time. The frequency probe below occurs only in the proof that
the same subtraction is obtained on both contours. It does not modify
the momentum or the definition of the physical four-point function. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum MWZ.Pure MWZ.GeneralDiff
open MWZ.Sector (clip ray shrink shrinking)
open MWZ.ExchangeDiff (surface closing)
variable {d D θ s e x : ℝ} {K : Mom} (hθ : Allowed θ θ)
   (hd : 0<d) (hD : 0<D) (cfg : Config d D K) (hs : 0<s) (sm : s≤d/4)
   (p : Model)

include hθ hd hD cfg hs sm

lemma contour_reference (w : Cutoffs) (he : 0<e) (le : e≤1) :
    Tendsto (fun n => full w p K θ (shrink p.m s n) e)
      atTop (𝓝 (subtraction w p K s e)) := by
  rw [ref_value w hθ hd hD cfg hs sm p he le]
  have t := (compare_phase w hθ p hd hD cfg hs sm he le).const_sub (full w p K θ s e)
  exact t.congr (fun n => sub_sub_cancel _ _)

theorem contour_anchor (hx : 0<x) (lx : x≤1) :
    Tendsto (fun n => full (surface x) p K θ (shrink p.m s n) 0)
      atTop (𝓝 (anchor (surface x) p K s)) := by
  have hw : -1≤(surface x).b := by rw [closing hx];linarith
  obtain ⟨C,_,b⟩ := uniform_damping _ hθ hd cfg p hw
  have l : Tendsto (fun e : ℝ => C*(2*e/(-(surface x).b)^12)) pos0 (𝓝 0) := by
    simpa using (((show Tendsto (fun e : ℝ => e) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).div_const
      ((-(surface x).b)^12)).const_mul C
  have u := ref_off hθ hd hD cfg hs sm p hx lx
  rw [anchor,u.limUnder_eq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have j : 0 < ε/3 := by positivity
  obtain ⟨e,q,r,v⟩ := ((show ∀ᶠ e in pos0, e ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT one_pos).and ((l.eventually (gt_mem_nhds j)).and
      (Metric.tendsto_nhds.mp u (ε/3) j))).exists
  have t := contour_reference hθ hd hD cfg hs sm p (surface x) q.1 q.2.le
  have m := shrinking p.m (Action.mu_pos p.principal) hs
  filter_upwards [m.eventually (Ioo_mem_nhdsGT (by positivity : 0<d/4)),
    Metric.tendsto_nhds.mp t (ε/3) j] with n hn h
  have g := (b _ _ hn.1 hn.2.le q.1.le).trans_lt r
  rw [← dist_eq_norm] at g
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  apply lt_of_lt_of_eq (add_lt_add g ((dist_triangle _ _ _).trans_lt (add_lt_add h v)))
  ring

omit hD sm in
theorem probe_past (w : Cutoffs) (he : 0≤e) : ∀ᶠ n in atTop,
    Tendsto (contour w p K θ (shrink p.m s n) e) atBot
      (𝓝 (full w p K θ (shrink p.m s n) e)) := by
  filter_upwards [(shrinking p.m (Action.mu_pos p.principal) hs).eventually
    (Ioo_mem_nhdsGT (by positivity : 0<d/4))] with n hn
  exact past w hθ hd cfg hn.1 hn.2.le p he

end MWZ.BDOrderA
