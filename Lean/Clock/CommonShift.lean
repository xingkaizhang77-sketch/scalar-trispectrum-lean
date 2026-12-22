module
public import Clock.CommonLate
import all Clock.PairShift

/-! Direct check of the old shift identity with a moving future endpoint.
This route takes C to the past with the B past endpoint held fixed.
The common-endpoint graph calculation does not need this order. -/
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.PairFlux
open InIn

variable {r m : ℝ} {ι : Type} {f : Filter ι}

private lemma weighted_bound {u : Wave} (s : ℂ) (hs : s^2=1)
    {a : ℝ} (ha : a < 0) (hu : Controlled a u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, a ≤ x → x < 0 → ‖test m r s hs x * u x‖ ≤ K := by
  obtain ⟨C,hC,g⟩ := hu
  have pn : ∀ x : ℝ, ‖plane r s (extNorm r) x‖ = ‖extNorm r‖ := by
    intro x
    rcases sq_eq_one_iff.mp hs with e|e <;> simp [plane,e,Complex.norm_exp]
  have na := neg_pos.mpr ha
  refine ⟨C * ‖(r:ℂ)^2‖ * ‖extNorm r‖ * (-a),by positivity,?_⟩
  intro x ha' hx
  have pt := neg_pos.mpr hx
  have p : ‖power (Δ m) x‖ = Real.sqrt ((-x)^3) := by
    rw [power,norm_cpow_eq_rpow_re_of_pos pt,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul pt.le]
    norm_num [Δ,ix]
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (g x ha' hx) (norm_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_neg ha') (by positivity))
  apply le_of_eq
  simp only [test,external,light,norm_mul,p,norm_pow,norm_div,norm_neg,norm_one,
    norm_real,Real.norm_eq_abs,abs_of_neg hx,pn]
  have sq := Real.sq_sqrt (pow_nonneg pt.le 3)
  have n := hx.ne
  field_simp
  norm_num [neg_pow] at sq
  linear_combination (|r|^2 * ‖extNorm r‖ * C) * sq

private lemma int_bound {u : Wave} (s : ℂ) (hs : s^2=1)
    {a : ℝ} (ha : a < 0) (hu : Controlled a u) (c : ι → Cutoffs)
    (hb : Tendsto (fun i => (c i).b) f future) :
    IsBoundedUnder (· ≤ ·) f (fun i => ‖∫ x in a..(c i).b, test m r s hs x * u x‖) := by
  obtain ⟨K,hK,g⟩ := weighted_bound (m := m) (r := r) s hs ha hu
  refine ⟨K * (-a),?_⟩
  change ∀ᶠ i in f, ‖∫ x in a..(c i).b, test m r s hs x * u x‖ ≤ K * (-a)
  filter_upwards [hb.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha))] with i hi
  have h : a ≤ (c i).b := le_of_lt hi
  change ‖∫ x in a..(c i).b, test m r s hs x * u x‖ ≤ _
  have b := (c i).hb
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  · intro x hx
    rw [uIoc_of_le h] at hx
    exact g x hx.1.le (hx.2.trans_lt b)

private lemma one_branch (l s : ℝ) (hs : (s:ℂ)^2=1) (d h : ℂ) (D : Kernel r (Δ m))
    (hm : m ≠ 0) (inU : BDData r (-s) D.u D.du) (inV : BDData r s D.v D.dv)
    (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) (c : ι → Cutoffs)
    (ha : Tendsto (fun i => (c i).a) f atBot) (hb : Tendsto (fun i => (c i).b) f future)
    {a : ℝ} (hn : a < 0) :
    let G := fun i => rawMix l s hs (extNorm r) d h D (c i)
    let H := fun i => shiftMix l s hs (extNorm r) d h D hh (c i)
    let W := test m r s hs
    Tendsto (fun i => (∫ x in a..(c i).b, W x * (G i).f x) -
      (∫ x in a..(c i).b, W x * (H i).f x)) f (𝓝 0) := by
  intro G H W
  obtain ⟨P,Q,hP,hQ,e⟩ := shift_coefficients l s hs (extNorm r) d h D hm inU inV hh c ha hb
  have t := (hP.zero_mul_isBoundedUnder_le (g := fun i => ∫ x in a..(c i).b, W x * D.u x)
    (int_bound s hs hn (free_control D.hu hm a).1 c hb)).add
    (hQ.zero_mul_isBoundedUnder_le (g := fun i => ∫ x in a..(c i).b, W x * D.v x)
      (int_bound s hs hn (free_control D.hv hm a).1 c hb))
  rw [add_zero] at t
  apply t.congr
  intro i
  have w : IntervalIntegrable W volume a (c i).b := test_int m r s hs ⟨a,_,hn,(c i).hb⟩
  have ai {F : Wave} (k : Bulk.Reg F) := w.mul_continuousOn (k.mono (negInterval hn (c i).hb))
  have hu : Bulk.Reg D.u := fun x hx => (D.hu.d x hx).continuousAt.continuousWithinAt
  have hv : Bulk.Reg D.v := fun x hx => (D.hv.d x hx).continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ai hu).const_mul _) ((ai hv).const_mul _),
    ← intervalIntegral.integral_sub (ai (G i).cont) (ai (H i).cont)]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  have eq : (G i).f x - (H i).f x = D.u x * P i + D.v x * Q i :=
    (e i x (negInterval hn (c i).hb hx)).1
  rw [← mul_sub,eq]
  ring

/-- B and C end at precisely the same moving time. The early endpoint
of B is fixed here. Either SK branch has a vanishing shift error. -/
theorem window_shared (l : ℝ) (V : Vacuum r m) (d h : ℂ)
    (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) (hm : m ≠ 0) (c : ι → Cutoffs)
    (ha : Tendsto (fun i => (c i).a) f atBot)
    (hb : Tendsto (fun i => (c i).b) f future) (a : ℝ) (hn : a < 0) :
    Tendsto (fun i =>
      original l V d h ⟨a,(c i).b,hn,(c i).hb⟩ (c i) -
      reduced l V d h hh ⟨a,(c i).b,hn,(c i).hb⟩ (c i)) f (𝓝 0) := by
  have u := one_branch l 1 (by norm_num) d h (reverse V.kernel)
    hm (backward_data V) V.posData hh c ha hb hn
  have v := one_branch l (-1) (by norm_num) d h V.kernel
    hm (by simpa [Vacuum.kernel] using V.posData) V.negData hh c ha hb hn
  have z := (u.sub v).const_mul (4*(r:ℂ)^6)
  rw [sub_zero,mul_zero] at z
  apply z.congr
  intro i
  simp only [rawMix,shiftMix,ofReal_one,ofReal_neg,neg_neg,swapped]
  simp only [original,reduced,stripped,pair,Pi.smul_apply,smul_eq_mul]
  rw [sub_sub_sub_comm,mul_sub]
  simp only [rawReturn,rawForward,test,shiftedBranch,minus,plus,lhs,Sample.G,Sample.U,
    bare,external,phaseSource,charge,Cutoffs.window,shiftSol,shifted,Window.solve,
    full,neutral,light,ofReal_neg,ofReal_one]


/-- Explicit equality of both physical readings, including both
placements. Existence of these limits is proved on each side. -/
theorem same_limits (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d h : ℂ) :
    abel (observation (fun c => -Bulk.cubic d l *
      (CommonLate.commonBare l V c + CommonLate.commonBare l V c))) =
    abel (observation (fun c => -Bulk.cubic d l * (rawBare l V c + rawBare l V c))) ∧
    abel (observation (fun c => -Bulk.cubic d l *
      (CommonLate.commonDerivative l V d h c + CommonLate.commonDerivative l V d h c))) =
    abel (observation (fun c => -Bulk.cubic d l *
      (rawDerivative l V d h c + rawDerivative l V d h c))) := by
  rw [abel_eq (CommonLate.read_common_M l V hm d).2,abel_eq (read_raw_M l V hm d).2,
    abel_eq (CommonLate.read_common_N l V hm d h).2,abel_eq (read_raw_N l V hm d h).2]
  exact ⟨rfl,rfl⟩

end Clock.Bulk.SK.PairFlux
