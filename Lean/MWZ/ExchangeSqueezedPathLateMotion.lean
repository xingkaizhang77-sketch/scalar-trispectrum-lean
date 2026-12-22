module
public import MWZ.ExchangeSqueezedPathLateBase

/-! Allow the regulator and all hard momenta to vary together. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeDirect
open Clock.Bulk.SoftRetarded

structure Tests (F : ℝ → Wave) (G : Wave) : Prop where
  envelope : ∃ B : ℝ, ∀ᶠ q in pos0, ∀ t ∈ late, ‖F q t * Bulk.power (3/2) t‖ ≤ B*profile t
  point : ∀ t ∈ late, Tendsto (fun q => F q t) pos0 (𝓝 (G t))
  regular : ∀ q, Bulk.Reg (F q)

variable {p : Model} {a : Bool} {R Y Z : ℝ} {r y z E : ℝ → ℝ}
  (hr : 0<R) (hy : 0<Y) (hz : 0<Z)
  (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) (dz : Tendsto z pos0 (𝓝 Z))
  (de : Tendsto E pos0 (𝓝 0)) (ne : ∀ᶠ q in pos0, 0≤E q)

include hr dr in
lemma normMoves : Tendsto (fun q => extNorm (r q)) pos0 (𝓝 (extNorm R)) :=
  (show ContinuousAt extNorm R by unfold extNorm;fun_prop (disch := simp [hr.ne'])).tendsto.comp dr

include hr dr in
lemma legMoves (a : Bool) (t : ℝ) : Tendsto (fun q => (Dyson.leg (r q) a).f t)
    pos0 (𝓝 ((Dyson.leg R a).f t)) :=
  (show ContinuousAt (fun x => (Dyson.leg x a).f t) R by
    simp only [Dyson.leg,Bulk.external,Bulk.light,plane,extNorm]
    fun_prop (disch := simp [hr.ne'])).tendsto.comp dr

include de in
lemma dampMoves (t : ℝ) : Tendsto (fun q => InIn.damping (E q) (-t))
    pos0 (𝓝 (InIn.damping 0 (-t))) :=
  (show Continuous (fun e => InIn.damping e (-t)) by
    unfold InIn.damping;fun_prop).continuousAt.tendsto.comp de

lemma regPow (w : ℂ) : Bulk.Reg (Bulk.power w) :=
  fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt

lemma regSub (l e : ℝ) (U V W : Wave) (N : ℂ) (h : Bulk.Reg U) (k : Bulk.Reg V) (d : Bulk.Reg W) :
    Bulk.Reg (subtracted l e U V W N) := by
  have g : Continuous (fun t => InIn.damping e (-t)) := by unfold InIn.damping;fun_prop
  exact ((regPow _).mul ((g.continuousOn.mul ((h.mul k).mul d)).sub continuousOn_const)).div
    (continuous_ofReal.pow 4).continuousOn
      (fun _ hy => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))

lemma regLeg (a : Bool) (x : ℝ) : Bulk.Reg (Dyson.leg x a).f :=
  (leg_growth _ _ (Dyson.branch_sq a)).1

include hr hy dr dy de ne
lemma testsT (p : Model) (a : Bool) :
    Tests (fun q => two p a (r q) (y q) (E q)) (two p a R Y 0) := by
  have n := (normMoves hr dr).mul (normMoves hy dy)
  constructor
  · let C := ‖ExchangeArm.norm₂ R Y‖+1
    let D := |R|+|Y|+1
    have hC : 0≤C := by unfold C;positivity
    have hD : 0≤D := by unfold D;positivity
    refine ⟨cost C D,?_⟩
    filter_upwards [n.norm.eventually (gt_mem_nhds (lt_add_one _)),
      (dr.abs.add dy.abs).eventually (gt_mem_nhds (lt_add_one _)),
      de.eventually (gt_mem_nhds one_pos),ne] with q top h e d
    have u : |r q|+|y q| < D := h
    intro x hx
    apply le_trans _ (envelope hC hD ⟨d,e.le⟩ hx p.l)
    exact ExchangeArm.twoBound a (by linarith [abs_nonneg (y q)]) (by linarith [abs_nonneg (r q)]) top.le
  · intro t _
    have b := (dampMoves de t).mul (((legMoves hr dr a t).mul (legMoves hy dy a t)).mul_const 1)
    exact (((b.sub n).const_mul (Bulk.power (ix p.l) t)).div_const ((t:ℂ)^4)).const_mul (-MWZ.sign a)
  · exact fun _ => continuousOn_const.mul
      (regSub _ _ _ _ _ _ (regLeg _ _) (regLeg _ _) continuousOn_const)

include hz dz
lemma testsD (p : Model) (a : Bool) :
    Tests (fun q => ExchangeDirect.three p a (r q) (y q) (z q) (E q)) (ExchangeDirect.three p a R Y Z 0) := by
  have n := ((normMoves hr dr).mul (normMoves hy dy)).mul (normMoves hz dz)
  constructor
  · let C := ‖ExchangeDirect.N R Y Z‖+1
    let D := |R|+|Y|+|Z|+1
    have hC : 0≤C := by unfold C;positivity
    have hD : 0≤D := by unfold D;positivity
    refine ⟨cost C D,?_⟩
    filter_upwards [n.norm.eventually (gt_mem_nhds (lt_add_one _)),
      ((dr.abs.add dy.abs).add dz.abs).eventually (gt_mem_nhds (lt_add_one _)),
      de.eventually (gt_mem_nhds one_pos),ne] with q top h e d
    have u : |r q|+|y q|+|z q| < D := h
    intro x hx
    apply le_trans _ (envelope hC hD ⟨d,e.le⟩ hx p.l)
    refine major a ?_ ?_ ?_ top.le
    all_goals linarith [abs_nonneg (r q),abs_nonneg (y q),abs_nonneg (z q)]
  · intro t _
    have b := (dampMoves de t).mul (((legMoves hr dr a t).mul
      (legMoves hy dy a t)).mul (legMoves hz dz a t))
    exact (((b.sub n).const_mul (Bulk.power (ix p.l) t)).div_const ((t:ℂ)^4)).const_mul (-MWZ.sign a)
  · exact fun _ => continuousOn_const.mul
      (regSub _ _ _ _ _ _ (regLeg _ _) (regLeg _ _) (regLeg _ _))

end MWZ.ExchangeLate
