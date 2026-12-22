module
public import MWZ.OrdersAverage
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum (pos0)

theorem Opened {f : ℝ → Wave} {g : Wave} {l : ℂ}
    (a : ∀ e, 0<e → Tendsto (f e) atBot (𝓝 (g e)))
    (b : Tendsto g pos0 (𝓝 l)) : Proven (fun e w => f e w.1) l := by
  refine ⟨⟨_,b,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨_,a e he,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    ⟨_,b,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨fun _ => g e,tendsto_const_nhds,.of_forall fun _ => a e he⟩⟩,
    ⟨fun _ => l,tendsto_const_nhds,.of_forall fun _ =>
    ⟨_,b,Eventually.mono self_mem_nhdsWithin fun e he => a e he⟩⟩,
    _,b,Eventually.mono self_mem_nhdsWithin fun e he => (a e he).comp tendsto_fst⟩

structure AtZero (f : Wave) : Prop where
  c : ContinuousOn f (Ioi 0)
  small : IntervalIntegrable (fun x : ℝ => (x:ℂ)*f x) volume 0 1
variable {f : Wave} {x : ℂ}
namespace AtZero
lemma upto (h : AtZero f) {r : ℝ} (hr : 0<r) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)*f x) volume 0 r :=
  h.small.trans (((continuous_ofReal.continuousOn.mul h.c).mono
    (General.uIcc_subset_Ioi one_pos hr)).intervalIntegrable)
lemma interval (h : AtZero f) (e : ℝ) {r : ℝ} (hr : 0<r) :
    IntervalIntegrable (fun x => weightAt e x*f x) volume 0 r := by
  convert (h.upto hr).continuousOn_mul (g:=fun x : ℝ => (e:ℂ)^2*exp (-(e:ℂ)*x))
    (by fun_prop) using 1
  funext t; simp only [weightAt];ring
def near (f : Wave) (e r : ℝ) := ∫ x in (0:ℝ)..r, weightAt e x*f x
lemma near_zero (h : AtZero f) (e : ℝ) : Tendsto (near f e) pos0 (𝓝 0) := by
  have v := (intervalIntegral.continuousWithinAt_primitive (b₀:=0) (b₁:=0) (b₂:=1)
    (a:=(0:ℝ)) (f:=fun x => weightAt e x*f x) (μ:=volume) (measure_singleton 0)
    (by simpa using h.interval e one_pos)).tendsto
  rw [intervalIntegral.integral_same] at v
  exact v.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
lemma near_switch (h : AtZero f) {r : ℝ} (hr : 0<r) :
    Tendsto (fun e => near f e r) pos0 (𝓝 0) := by
  rw [show (0:ℂ) = ∫ t in (0:ℝ)..r, (0:ℂ) by simp]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ‖(t:ℂ)*f t‖)
  · exact .of_forall fun e => (intervalIntegrable_iff.mp (h.interval e hr)).1
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    refine .of_forall fun t ht => ?_
    rw [uIoc_of_le hr.le] at ht
    rw [weightAt,show (e:ℂ)^2*t*exp (-(e:ℂ)*t)*f t =
      ((e:ℂ)^2*exp (-(e:ℂ)*t))*(t*f t) by ring,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos he.1,norm_exp]
    apply (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ he.1.le he.2.le)).trans
    simp only [Real.exp_le_one_iff,neg_mul,neg_re,← ofReal_mul,ofReal_re,Left.neg_nonpos_iff]
    exact mul_nonneg he.1.le ht.1.le
  · exact (h.upto hr).norm
  · refine .of_forall fun t _ => ?_
    have c : Continuous (fun e => weightAt e t*f t) := by unfold weightAt;fun_prop
    simpa [weightAt] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
def uptoT (f : Wave) (e T : ℝ) := damping e (-T)*f (-T) + near f e (-T)
lemma diff (h : AtZero f) {r T : ℝ} (hr : r<0) (ht : T<0) (e : ℝ) :
    mean (fun w => f (-w.a)) e (T,r) = uptoT f e T - near f e (-r) := by
  have j := intervalIntegral.integral_add_adjacent_intervals
    (h.interval e (neg_pos.mpr hr)) (((h.interval e (neg_pos.mpr ht)).symm.trans
      (h.interval e (neg_pos.mpr hr))).symm)
  have s (t : ℝ) (v : 0<t) : sampleAt (fun w => f (-w.a)) (-r) t = f t := by
    rw [sampleAt,dite_eq_left ⟨neg_pos.mpr hr,v⟩,neg_neg]
  simp only [mean,uptoT,near,s _ (neg_pos.mpr ht)]
  rw [← j,add_sub_assoc,add_sub_cancel_left]
  congr 1
  apply intervalIntegral.integral_congr
  intro t v;dsimp only
  rw [s _ (General.uIcc_subset_Ioi (neg_pos.mpr hr) (neg_pos.mpr ht) v)]

theorem stable (h : AtZero f) (l : Reads (fun w => f (-w.a)) x) :
    Stable (fun w => f (-w.a)) x := by
  constructor
  · intro r hr
    apply (h.c.mono (Ici_subset_Ioi.mpr hr)).congr
    intro t v;rw [sampleAt,dite_eq_left ⟨hr,hr.trans_le v⟩,neg_neg]
  obtain ⟨L,a,b⟩ := l.2
  have g (e : ℝ) (he : 0<e) : Tendsto (uptoT f e) atBot (𝓝 (L e)) := by
    have s := ((a e he).add (h.near_zero e)).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_neg_atBot_atTop (G:=ℝ)))
    rw [add_zero] at s
    apply s.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    have k := neg_lt_zero.mpr (inv_pos.mpr (neg_pos.mpr ht))
    simp only [Function.comp_apply,←mean_eq,diagonal,inv_inv,neg_neg,h.diff k ht,sub_add_cancel]
  have t := Timed (f:=fun e r => near f e (-r)) (g:=fun _ => 0) (u:=fun _ => 0)
    (fun e _ => (h.near_zero e).comp neg_of_future) tendsto_const_nhds
    (fun _ r => h.near_switch (neg_pos.mpr r)) tendsto_const_nhds
  have r := (Opened g b).sub t
  rw [sub_zero] at r
  exact r.congr fun e _ _ _ ht _ hr => (h.diff hr (ht.trans neg_one_lt_zero) e).symm
end AtZero
end MWZ.Orders
