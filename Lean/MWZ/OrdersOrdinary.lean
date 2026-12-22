module
public import MWZ.OrdersOpening
import all Clock.OuterCutLimit
import all Clock.UniformFutureLimit
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum (pos0)
variable {f : Wave} {x : ℂ}

lemma weight_L1 {R e : ℝ} (hR : 0<R) (he : 0<e) :
    (∫ t in Ioi R, ‖weightAt e t‖) ≤ 1 := by
  have u : (∫ t in Ioi R, ↑‖weightAt e t‖) = damping e R := by
    rw [← OuterCut.weight_mass hR he]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [norm_wt he (hR.trans ht)]
    simp [wt,weightAt]
  rw [integral_complex_ofReal,D_eq] at u
  rw [ofReal_inj.mp u]
  unfold D
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
  exact Real.add_one_le_exp _

lemma AtZero.tail (h : AtZero f) (a : Tendsto f atTop (𝓝 x))
    {e R d : ℝ} (he : 0<e) (hR : 0<R) (hd : 0<d)
    (u : ∀ t, R ≤ t → ‖f t - x‖ ≤ d) :
    ∃ U, ‖U‖ ≤ d ∧ Tendsto (fun r => InIn.average e r f)
      pos0 (𝓝 (near f e R + (damping e R * x + U))) := by
  let g := fun t => weightAt e t * (f t - x)
  have k := OuterCut.weight_int hR he
  have j : ∀ᵐ t ∂volume.restrict (Ioi R), ‖g t‖ ≤ ‖weightAt e t‖ * d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold g;rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (u t ht.le) (norm_nonneg _)
  have i : IntegrableOn g (Ioi R) :=
    (k.norm.mul_const d).mono'
      (((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
        ((h.c.mono (Ioi_subset_Ioi hR.le)).sub continuousOn_const)).aestronglyMeasurable
        measurableSet_Ioi) j
  refine ⟨∫ t in Ioi R, g t,(norm_integral_le_of_norm_le (k.norm.mul_const d) j).trans ?_,?_⟩
  · rw [integral_mul_const];exact mul_le_of_le_one_left hd.le (weight_L1 hR he)
  have z := intervalIntegral_tendsto_integral_Ioi _ ((k.mul_const x).add i)
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have y : (fun t => weightAt e t * x)+g = fun t => weightAt e t * f t := by
    funext t;simp [g,mul_sub]
  rw [Pi.add_def,integral_add (k.mul_const x) i,integral_mul_const,OuterCut.weight_mass hR he] at z
  simp only [show ∀ t, weightAt e t * x + g t = weightAt e t * f t from
    fun t => congrFun y t] at z
  have l := ((OuterCut.damp_zero he).mul a).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have s := l.add (((h.near_zero e).const_sub (near f e R)).add z)
  rw [zero_mul,zero_add,sub_zero] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have I := h.interval e hr
  have J := h.interval e hR
  have K := h.interval e (inv_pos.mpr (mem_Ioi.mp hr))
  simp only [Function.comp_apply,near,InIn.average]
  rw [← intervalIntegral.integral_add_adjacent_intervals I (I.symm.trans J),
     add_sub_cancel_left,intervalIntegral.integral_add_adjacent_intervals (I.symm.trans J)
     (J.symm.trans K)]

lemma AtZero.ordinary (h : AtZero f) (a : Tendsto f atTop (𝓝 x)) :
    Stable (fun w => f (-w.a)) x := by
  have bound (d : ℝ) (hd : 0<d) : ∃ R : ℝ, 0<R ∧ ∀ e, 0<e →
      ∃ U, ‖U‖ ≤ d ∧ Tendsto (fun r => InIn.average e r f)
        pos0 (𝓝 (near f e R + (damping e R*x + U))) := by
    obtain ⟨R,j⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp a d hd)
    exact ⟨max R 1,by positivity,fun _ he => h.tail a he (by positivity) hd
      (fun t ht => by rw [←dist_eq_norm]; exact (j _ ((le_max_left _ _).trans ht)).le)⟩
  have g (r t : ℝ) (hr : 0<r) (ht : 0<t) :
      sampleAt (fun w => f (-w.a)) r t = f t := by
    rw [sampleAt,dite_eq_left ⟨hr,ht⟩,neg_neg]
  apply h.stable
  constructor
  · intro e r _ hr hs
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      ((h.c.mono (General.uIcc_subset_Ioi hr (inv_pos.mpr hr))).congr
        (fun t ht => g r t hr (pos hr hs ht)))).intervalIntegrable
  let L := fun e => limUnder pos0 (fun r => InIn.average e r f)
  refine ⟨L,?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro e he
    obtain ⟨_,_,u⟩ := bound 1 one_pos
    obtain ⟨_,_,t⟩ := u _ he
    rw [show L e = _ from t.limUnder_eq]
    apply t.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    exact (average_ext e r hr.1 hr.2 (fun t ht => g r t hr.1 ht)).symm
  intro d hd
  obtain ⟨R,hR,b⟩ := bound (d/2) (half_pos hd)
  have j : Continuous (fun e => damping e R*x) := by unfold damping;fun_prop
  have z := (h.near_switch hR).add ((j.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  rw [zero_add,show damping 0 R*x=x by simp [damping]] at z
  filter_upwards [Metric.tendsto_nhds.mp z _ (half_pos hd),self_mem_nhdsWithin] with e he hp
  obtain ⟨U,u,i⟩ := b _ hp
  rw [show L e = _ from i.limUnder_eq,←add_assoc,dist_eq_norm,add_sub_right_comm]
  rw [dist_eq_norm] at he
  exact (norm_add_le _ _).trans_lt (by linarith)
end MWZ.Orders
