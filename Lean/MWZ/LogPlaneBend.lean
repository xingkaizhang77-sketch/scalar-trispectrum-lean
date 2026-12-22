module
public import MWZ.LogPlanePaper
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A smooth pair of reflected paths. Both contour endpoints remain fixed. The angle tends pointwise to a constant as the endpoints recede. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window
variable (w : Cutoffs) (b : Bool) (θ : ℝ)
def taper (t : ℝ) := (1-t/w.a)*(1-w.b/t)
def speed (t : ℝ) := (-1/w.a)*(1-w.b/t)+(1-t/w.a)*(w.b/t^2)
lemma taper_der {t : ℝ} (h : t<0) : HasDerivAt (taper w) (speed w t) t := by
  have a := (hasDerivAt_id' t).div_const w.a
  have c := (hasDerivAt_const t w.b).div (hasDerivAt_id' t) h.ne
  apply ((a.const_sub 1).mul (c.const_sub 1)).congr_deriv
  simp [speed,neg_div]

def dir := (if b then -I else I) * θ
def bend : Path w where
  z a t := edge t + dir a θ * taper w t
  d a t := (t:ℂ)⁻¹ + dir a θ * speed w t
  der a _ ht := (edge_der (ht.2.trans_lt w.hb)).add
    ((taper_der w (ht.2.trans_lt w.hb)).ofReal_comp.const_mul _)
  cont a := by
    have n : ∀ t ∈ Icc w.a w.b, t ≠ 0 := fun _ ht => (ht.2.trans_lt w.hb).ne
    have j : ContinuousOn (speed w) (Icc w.a w.b) := by
      unfold speed
      exact (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.div continuous_id.continuousOn n))).add
          ((continuousOn_const.sub (continuous_id.div_const _).continuousOn).mul
            (continuousOn_const.div (continuous_id.pow 2).continuousOn fun t ht => pow_ne_zero 2 (n t ht)))
    exact ((straight w).cont a).add (continuousOn_const.mul (continuous_ofReal.comp_continuousOn j))

lemma anchors : sameEnds (bend w θ) (straight w) := by
  intro a
  simp [endpoints,bend,straight,taper,div_self (ofReal_ne_zero.mpr w.ha.ne),div_self (ofReal_ne_zero.mpr w.hb.ne)]

def reflect : Family where
  run w _ _ _ _ := bend w θ
  fixed w _ _ _ _ := anchors w θ

lemma between {t : ℝ} (h : t ∈ Icc w.a w.b) : taper w t ∈ Icc (0:ℝ) 1 := by
  have n := h.2.trans_lt w.hb
  have aux {x y : ℝ} (hy : y<0) (hx : x<0) (l : y≤x) : 1-x/y ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff_of_neg hy).mpr (by simpa)),sub_le_self _ (div_nonneg_of_nonpos hx.le hy.le)⟩
  have u := aux w.ha n h.1
  have v := aux n w.hb h.2
  exact ⟨mul_nonneg u.1 v.1,(mul_le_mul u.2 v.2 v.1 zero_le_one).trans_eq (one_mul _)⟩

lemma interior (t : ℝ) :
    Tendsto (fun y => (bend (Switch.windowAt y) θ).z b t)
      Tilt.ends (𝓝 (edge t + dir b θ)) := by
  have a : Tendsto Prod.fst Tilt.ends atBot := tendsto_fst
  have d : Tendsto Prod.snd Tilt.ends (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun y : ℝ × ℝ => (1-t/y.1)*(1-y.2/t)) Tilt.ends (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub (((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp a).const_mul t)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (d.div_const t))
  apply (show Tendsto (fun y : ℝ × ℝ => edge t + dir b θ * ↑((1-t/y.1)*(1-y.2/t))) Tilt.ends
    (𝓝 (edge t + dir b θ)) from by simpa using (h.ofReal.const_mul (dir b θ)).const_add (edge t)).congr'
  filter_upwards [Tilt.allowed_ends] with y hy
  simp only [bend,taper,Switch.windowAt,dite_eq_left hy]
end MWZ.LogPlane
