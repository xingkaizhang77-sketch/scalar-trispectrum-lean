module
public import Clock.SoftRetardedFull
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late

variable {k m a : ℝ} {D F G u du : Wave}

def Edge (f : Wave) (z : ℂ) := (fun t => f t - z) =O[future] fun t => t
def Good (f : Wave) := Reg f ∧ bounded f
def Small (f : Wave) := Reg f ∧ quad f

lemma bconst (z : ℂ) : bounded (fun _ => z) :=
  (tendsto_const_nhds (x := z)).isBigO_one ℝ
lemma bmul {f g : Wave} (h : bounded f) (j : bounded g) : bounded (fun x => f x * g x) := by
  simpa using h.mul j
lemma Edge.bd {f : Wave} {z : ℂ} (h : Edge f z) : bounded f := by
  unfold Edge at h
  have ht : Tendsto (fun x : ℝ => x) future (𝓝 0) := nhdsWithin_le_nhds
  have p := (h.trans_tendsto ht).add_const z
  simp only [zero_add,sub_add_cancel] at p
  exact p.isBigO_one ℝ
lemma Edge.mul {f g : Wave} {x y : ℂ} (hf : Edge f x) (hg : Edge g y) :
    Edge (fun t => f t*g t) (x*y) := by
  have hb := hg.bd
  unfold Edge at *
  have p := hf.mul hb
  simp only [mul_one] at p
  apply (p.add (hg.const_mul_left x)).congr_left
  intro t
  ring
lemma Edge.add {f g : Wave} {x y : ℂ} (hf : Edge f x) (hg : Edge g y) :
    Edge (fun t => f t+g t) (x+y) := by
  unfold Edge at *
  apply (hf.add hg).congr_left
  intro t
  ring
lemma econst (z : ℂ) : Edge (fun _ => z) z := by
  apply IsBigO.of_bound 1
  filter_upwards with t
  simp
lemma qEdge (h : quad F) : Edge F 0 := by
  unfold Edge
  simp only [sub_zero]
  apply h.trans
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with t ht
  rw [one_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_neg ht.2]
  nlinarith [ht.1,ht.2]

lemma modeSize (h : Free k (Δ m) u du) (hm : m ≠ 0) : Edge u 0 := by
  obtain ⟨C,hC,b⟩ := (free_control h hm (-1)).1
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_neg ht.2]
  apply (b t ht.1.le ht.2).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by linarith [ht.2],by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+t by linarith [ht.1])]⟩
lemma edge_zero {f : Wave} : Edge f 0 ↔ f =O[future] fun t => t := by
  simp only [Edge,sub_zero]
lemma ezmul {f g : Wave} (hf : Edge f 0) (hg : bounded g) : Edge (fun t => f t*g t) 0 := by
  rw [edge_zero] at *
  simpa using hf.mul hg

/-- At the turning point the two open SK lines agree. The local particular
solution is forced by the common constant source; the two Wightman integrals
left over after Green's identity multiply decaying heavy modes. -/
theorem latest_line (L : Kernel k (Δ m)) (P : Sol k (Δ m) D)
    (hm : m ≠ 0) (hf : Reg F) (hg : Reg G) (hF : quad (F-D)) (hG : quad (G-D))
    (ha : a < 0) :
    (fun x => plus L a x F G x - P.f x) =O[future] fun t => t := by
  have A := (coeff_limit P hm L.hv hf hF ha).isBigO_one ℝ
  have B := (coeff_limit P hm L.hu hg hG ha).isBigO_one ℝ
  have h := ((edge_zero.mp (modeSize L.hu hm)).mul A).sub
    ((edge_zero.mp (modeSize L.hv hm)).mul B)
  simp only [mul_one] at h
  apply h.congr' _ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have eq : L.u x * bracket P L.v L.dv x - L.v x * bracket P L.u L.du x = P.f x := by
    have hn := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
    unfold bracket
    field_simp
    linear_combination P.f x * L.wr x hx
  simp only [SoftRetarded.plus,intervalIntegral.integral_same]
  linear_combination -eq

lemma oscGood (l : ℝ) : Good (power (ix l)) := by
  refine ⟨fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt,?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp ht))]
  simp [ix]

lemma primitive (h : Reg F) (ha : a < 0) : Reg (fun x => ∫ t in a..x, F t) := by
  intro x hx
  have i : IntervalIntegrable F volume a x := (h.mono (negInterval ha hx)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right i
    (h.stronglyMeasurableAtFilter isOpen_Iio x hx)
    (h.continuousAt (Iio_mem_nhds hx))).continuousAt.continuousWithinAt

lemma lineReg (L : Kernel k (Δ m)) (hf : Reg F) (hg : Reg G) (ha : a < 0) :
    Reg (fun x => plus L a x F G x) := by
  have hu : Reg L.u := fun x hx => (L.hu.d x hx).continuousAt.continuousWithinAt
  have hv : Reg L.v := fun x hx => (L.hv.d x hx).continuousAt.continuousWithinAt
  simp only [SoftRetarded.plus,intervalIntegral.integral_same,zero_sub]
  exact (hu.mul (primitive (density_cont L.hv hf) ha)).add
    (hv.mul (primitive (density_cont L.hu hg) ha).neg)

lemma integratedSmall (h : Free k (Δ m) u du) (hm : m ≠ 0) (hf : Small F) (ha : a < 0) :
    Good (fun x => ∫ t in a..x, density u F t) := by
  have i := density_int h hm hf.1 hf.2 ha
  have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := a)
    (b₂ := 0) (a := a) (f := density u F) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right ha.le] using i)).tendsto
  exact ⟨primitive (density_cont h hf.1) ha,
    (e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ha))).isBigO_one ℝ⟩
end MWZ.Late
