module
public import MWZ.OrdersCTrace
import all Clock.ContactSurface
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.CPair
open MWZ.Spectrum (pos0)
variable {r m l : ℝ} {F G : Wave}

lemma surface (l m : ℝ) (f : Bulk.Reg F) (g : Bulk.Reg G) (u : quad (F-G))
    (h : Reads (fun w => (w.window l m).surf F - (w.window l m).surf G) 0) :
    Stable (fun w => (w.window l m).surf F - (w.window l m).surf G) 0 := by
  have b : bounded (Bulk.power (ix l)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp ht))]
    simp [ix]
  have k : Tendsto (fun t => SK.endpoint l m F t - SK.endpoint l m G t) future (𝓝 0) := by
    have d := ((b.times u).decay m).neg
    rw [neg_zero] at d
    apply d.congr'
    exact .of_forall fun t => by simp only [SK.endpoint,Pi.sub_apply];ring
  have p (s : ℂ) : Bulk.Reg (Bulk.power s) := fun _ h => (power_deriv _ _ h).continuousAt.continuousWithinAt
  have j : Bulk.Reg (fun x => -1/(x:ℂ)) := continuousOn_const.div continuous_ofReal.continuousOn
    (fun _ hx => ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  have y := ((j.pow 3).mul (p (Δ m))).mul (p (ix l))
  apply trace h ((y.mul f).sub (y.mul g)) k
  intro w
  simp only [Window.surf,Window.edge,Cutoffs.window,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  ring

open Clock.Bulk.SK.PairFlux
lemma contacts (l : ℝ) (V : Vacuum r m) (hm : m≠0) :
    Stable (stripped l V.kernel PairFlux.direct) (PairFlux.contact (l+m) r) ∧
    Stable (stripped l V.kernel localSurface) 0 ∧ Stable (stripped l V.kernel crossSurface) 0 := by
  let A := external r 1 (by norm_num)
  let B := external r (-1) (by norm_num)
  have u := light_jet r 1 (extNorm r) (by norm_num)
  have v := light_jet r (-1) (extNorm r) (by norm_num)
  have w : quad (A.f*A.f - B.f*B.f) := by
    apply ((u.prod u).value.sub (v.prod v).value).congr_left
    intro x
    simp [A,B,external]
  have k : quad (vel (dp A A)-vel (dp B B)) := by
    apply ((v.prod v).slope.sub (u.prod u).slope).congr_left
    intro x
    simp only [Pi.sub_apply,vel,Bulk.logDeriv,A,B,external,dp]
    ring
  have a := A.cf.mul A.cf
  have b := B.cf.mul B.cf
  have s := pair_surfaces_of_pos l m r V.pos
  have i := surface l m a b w s.1
  have j := surface l m (cvel (cdp A A)) (cvel (cdp B B)) k s.2.1
  have d := i.scale (4 * (r:ℂ)^6)
  have y := (j.add (i.scale (Δ m+ix l))).scale (4 * (r:ℂ)^6/2)
  simp only [mul_zero,zero_add] at d y
  refine ⟨?_,d,?_⟩
  · let C := 4 * (r:ℂ)^6
    have t : C ≠ 0 := by simp [C,V.pos.ne']
    have e := (read_direct l V).scale C⁻¹
    have q : Reads (fun w => (w.window l m).avg (A.f*A.f) - (w.window l m).avg (B.f*B.f))
        (C⁻¹*PairFlux.contact (l+m) r) := by
      apply reads_window e
      intro w _
      change _ = C⁻¹*(C*_); rw [inv_mul_cancel_left₀ t];rfl
    have h := (avg l hm a b w q).scale C
    rw [mul_inv_cancel_left₀ t] at h
    exact h
  apply y.congr
  intro w _
  change 4*(r:ℂ)^6*(Bulk.surface (w.window l m) (A.f*A.f) (dp A A) -
      Bulk.surface (w.window l m) (B.f*B.f) (dp B B)) = _
  unfold Bulk.surface
  ring

end MWZ.Orders.CPair
