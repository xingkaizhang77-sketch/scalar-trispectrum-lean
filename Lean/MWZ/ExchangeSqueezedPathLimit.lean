module
public import MWZ.ExchangeSqueezedPathRows

/-! Physical squeezed kinematics on the selected Wick sum, at fixed
regulators. No limiting direction or differentiability is required. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum
open MWZ.FiniteCollapsed

structure Family (R : ℝ) (i j s : ℝ → Vec) : Prop where
  radial : ∀ k, 0<k → mag (s k) = k
  near : ∀ᶠ k in pos0, Triangle R k (i k) (j k) (s k)

theorem realized {R : ℝ} (hR : 0<R) : ∃ i j s, Family R i j s := by
  have radial (k : ℝ) (hk : 0<k) : mag ![0,0,k] = k := by
    simp [mag,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq hk.le]
  refine ⟨fun k => Probe.Geometry.right R k 1, fun k => Probe.Geometry.right R k (-1),
    fun k => ![0,0,k],radial,?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with k hk kt
  have b : k ∈ Icc 0 R := ⟨(show 0<k from hk).le,(show k<R from kt).le⟩
  refine ⟨(Probe.Geometry.length hR b 1 (by norm_num)).2,
    (Probe.Geometry.length hR b (-1) (by norm_num)).2,radial k hk,?_⟩
  rw [(Probe.Geometry.duo R R k).2]
  ext t
  fin_cases t <;> simp

/-- The hard momenta in the selected Wick ledger are evaluated at the
same positive soft scale as the mixed soft leg, before taking any limit. -/
def actual (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e x k : ℝ) :=
  Selection.cube p B (i k) (j k) s e x k

def read (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e x k : ℝ) :=
  (actual p B i j s e x k - limUnder pos0 (actual p B i j s e x)) / (↑(k^(3/2:ℝ)):ℂ)

def pedestalColumn (p : Model) (r : Vec) (e x : ℝ) :=
  let z := constantTag p (-r) r e x spatial
  z + conj z

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f v : Wave}
  (h : EOM p g pot f v) (hp : Physical p P)
  {R : ℝ} {r : Vec} {i j s : ℝ → Vec}
  (hR : 0<R) (hr : mag r = R) (a : Family R i j s)
  {e x : ℝ} (he : 0<e) (hx : 0<x)

include hp hR hr he hx in
lemma fades : Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) *
    ((k:ℂ)^ix p.l * measuredTag p P (-r) r e x k spatial)) pos0 (𝓝 0) := by
  have hj := hR.trans_eq hr.symm
  have hi := hj.trans_eq (mag_flip r).symm
  have y := vanish_power.mul (soft_tag hp hi hj he hx spatial)
  rw [mul_zero] at y
  have a (b : Bool) : Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) *
      (channel p k (index p.m b) * rightEnd p (-r) r true (index p.m b) spatial e x)) pos0 (𝓝 0) := by
    have z := vanishes (index p.m b) vanish_power
    have u := z.mul_const (pref p * p.c * BD.g p.l p.m (index p.m b) *
      rightEnd p (-r) r true (index p.m b) spatial e x)
    rw [zero_mul] at u
    exact u.congr' (.of_forall fun k => by simp only [External.channel];ring)
  have b := y.add (tendsto_finsetSum Finset.univ fun b _ => a b)
  simp only [Finset.sum_const_zero,zero_add,← Finset.mul_sum,← mul_add,sub_add_cancel] at b
  exact (vanishes p.l b).congr' (.of_forall fun k => by ring)

include h hp hR hr a he hx
lemma column_limit : Tendsto (fun k => column p (f 0) r (s k) e x) pos0
    (𝓝 (pedestalColumn p r e x)) := by
  have hj := hR.trans_eq hr.symm
  have hi := hj.trans_eq (mag_flip r).symm
  have y := (fades hp hR hr he hx).add_const (constantTag p (-r) r e x spatial)
  rw [zero_add] at y
  apply (y.add (Complex.continuous_conj.continuousAt.tendsto.comp y)).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hu := a.radial k hk
  have hs := (show 0<k from hk).trans_eq hu.symm
  obtain ⟨v,w⟩ := layout h hp hi hj hs he hx spatial
  have d : (mag (s k):ℂ)^3 * orderedTag p (f 0) (-r) r (s k) true e x spatial =
      (↑(k^(3/2:ℝ)):ℂ) * ((k:ℂ)^ix p.l * measuredTag p P (-r) r e x k spatial) +
      constantTag p (-r) r e x spatial := by
    rw [v,mul_add,← mul_assoc,scale p hs,mul_inv_cancel_left₀ (pow_ne_zero 3 (ofReal_ne_zero.mpr hs.ne')),hu]
    ring
  simp only [Function.comp_apply,column,Fintype.sum_bool,w,mul_add,← d,map_mul,map_pow,conj_ofReal]

omit a in
lemma agree {k : ℝ} (hk : 0<k) (T : Triangle R k (i k) (j k) (s k)) :
    actual p (f 0) i j s e x k = Selection.cube p (f 0) (-r) r s e x k -
      correction R k * column p (f 0) r (s k) e x := by
  rw [actual,Selection.cube_eq]
  exact ledger_eq h hp hR hr he hx T hk

theorem physical_limit : Tendsto (actual p (f 0) i j s e x) pos0
    (𝓝 (baseline p (-r) r e x)) := by
  have hj := hR.trans_eq hr.symm
  have hi := hj.trans_eq (mag_flip r).symm
  have z : Tendsto (correction R) pos0 (𝓝 0) := by
    have c : Continuous (correction R) := by unfold correction;fun_prop
    simpa [correction] using c.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have y := (leading h hp hi hj a.radial he hx).sub (z.mul (column_limit h hp hR hr a he hx))
  rw [zero_mul,sub_zero] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin,a.near] with k hk T
  rw [agree h hp hR hr he hx hk T,Selection.cube_eq]

/-- Exact coefficient of the O(k²) difference between the full Wick
sum on the conserving triangle and the hard-pair reference. -/
theorem quadratic : Tendsto (fun k : ℝ => (actual p (f 0) i j s e x k -
    Selection.cube p (f 0) (-r) r s e x k)/(k:ℂ)^2) pos0
    (𝓝 (-pedestalColumn p r e x / (2*(R:ℂ)^2))) := by
  apply ((column_limit h hp hR hr a he hx).neg.div_const _).congr'
  filter_upwards [self_mem_nhdsWithin,a.near] with k hk T
  have hkn := ofReal_ne_zero.mpr (show 0<k from hk).ne'
  have hn := ofReal_ne_zero.mpr hR.ne'
  rw [agree h hp hR hr he hx hk T,correction]
  push_cast
  field_simp
  ring

theorem residual : Tendsto (fun k => read p (f 0) i j s e x k -
    Selection.extracted p (f 0) (-r) r s e x k) pos0 (𝓝 0) := by
  have hj := hR.trans_eq hr.symm
  have hi := hj.trans_eq (mag_flip r).symm
  have u := (leading h hp hi hj a.radial he hx).limUnder_eq
  rw [← Selection.cube_eq] at u
  have w : Tendsto (fun k : ℝ => (↑(k^(1/2:ℝ)):ℂ)) pos0 (𝓝 0) := by
    have c : Continuous (fun k : ℝ => (↑(k^(1/2:ℝ)):ℂ)) := by fun_prop (disch := norm_num)
    simpa [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] using c.continuousAt.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have z := (quadratic h hp hR hr a he hx).mul w
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have ht : 0 < k := hk
  have hn := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht (1/2:ℝ)).ne'
  have hm := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht (3/2:ℝ)).ne'
  have ha : k^2 = k^(1/2:ℝ) * k^(3/2:ℝ) := by
    rw [← Real.rpow_add ht,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]
  have hc := congrArg ofReal ha
  push_cast at hc
  rw [read,Selection.extracted,u,(physical_limit h hp hR hr a he hx).limUnder_eq,hc]
  field_simp
  ring

end MWZ.ExchangeSqueezed
