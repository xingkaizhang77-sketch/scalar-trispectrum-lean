module
public import Clock.EdgeTwoInitial
public import Clock.UniformFutureLimit
public import Clock.MeasuredEquation
/-! The signed quadratic concomitant with both time cutoffs in place.
The common Green data keep the future endpoint small uniformly in
the past cutoff. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

variable (l p q : ℝ) {r m : ℝ} (V : Vacuum r m) (hm : m ≠ 0)

private def coefficient₂ (m B : ℝ) (s : ℂ) (b : ℝ) :=
  ‖plane p s (extNorm p) b‖*‖plane q s (extNorm q) b‖*
    (B*‖Δ m + 2 - I*((p:ℂ)+q)*(s*b)‖ + B)

private lemma estimate {s : ℂ} {b B : ℝ} (hb : b < 0) (hs : s^2=1)
    {U W : ℂ} (hu : ‖U‖ ≤ B) (hw : ‖W‖ ≤ B) :
    ‖power (Δ m) b * (s*b)^2 * plane p s (extNorm p) b * plane q s (extNorm q) b *
      (U*(Δ m+↑(2:ℕ)-I*((p:ℂ)+q)*(s*b))-W)/(b:ℂ)^3‖ ≤
      ‖power (Δ m) b/b‖ * coefficient₂ p q m B s b := by
  have h : ∀ A C D G : ℂ,
      A*(s*b)^2*C*D*G/(b:ℂ)^3 = A/b*(C*D*G) := by
    intro A C D G
    have n := ofReal_ne_zero.mpr hb.ne
    rw [mul_pow,hs]
    field_simp
  rw [h,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul,norm_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) hw

private lemma small {B : ℝ} {c : Cutoffs}
    (hu : ‖fieldAt l V.kernel c.a c.b‖ ≤ B) (hv : ‖momentumAt l V.kernel c.a c.b‖ ≤ B) :
    ‖upperMoment l p q V.kernel c.a c.ha 2 c.b‖ ≤
      ‖power (Δ m) c.b/c.b‖ * (coefficient₂ p q m B (-1) c.b + coefficient₂ p q m B 1 c.b) := by
  let A := plus l p q V.kernel c
  let D := minus l p q V.kernel c
  let G := junction V.kernel (phaseSource l r (-1) (by norm_num))
    (phaseSource l r 1 (by norm_num)) c.a V.kernel.du V.kernel.dv
  have e : A.G.f c.b = fieldAt l V.kernel c.a c.b ∧ D.G.f c.b = A.G.f c.b ∧
      A.G.v c.b = G c.b ∧ D.G.v c.b = A.G.v c.b :=
    glue (c.window l m) V.kernel (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
      (ccharge (c.window l m) A.U) (ccharge (c.window l m) D.U)
  rw [upperMoment,dite_eq_left c.hb,mul_add]
  apply (norm_sub_le _ _).trans
  change ‖A.concomitant 2 c.b‖ + ‖D.concomitant 2 c.b‖ ≤ _
  unfold Sample.concomitant
  rw [e.2.1,e.2.2.2,e.1,e.2.2.1]
  exact add_le_add (estimate p q c.hb (s := -1) (by norm_num) hu hv)
    (estimate p q c.hb (s := 1) (by norm_num) hu hv)

include hm in
theorem future₂_zero (e : ℝ) (he : 0 < e) :
    Tendsto (fun a => observation (fun c => upperMoment l p q V.kernel c.a c.ha 2 c.b) e a)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := junction_uniform l V hm
  let f (b : ℝ) := coefficient₂ p q m B (-1) b + coefficient₂ p q m B 1 b
  have cf : Continuous f := by unfold f coefficient₂ plane; fun_prop
  have hf : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) future := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with a ha using neg_lt_zero.mpr ha
  have z := ((power_small m).norm.mul ((cf.tendsto 0).mono_left nhdsWithin_le_nhds)).comp hf
  rw [norm_zero,zero_mul] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  have pa := mem_Ioi.mp ha
  have la := mem_Iio.mp hs
  apply average_bound he pa la (by simp only [Function.comp_apply,f,coefficient₂]; positivity)
  intro t ht
  have pt := pos pa la ht
  have ha' : a ≤ t := by
    rw [uIcc_of_le (la.trans ((one_lt_inv₀ pa).mpr la)).le] at ht
    exact ht.1
  rw [sampleAt,dite_eq_left ⟨pa,pt⟩]
  obtain ⟨u,v⟩ := h (-t) (-a) (neg_le_neg ha') (neg_le_neg la.le) (neg_lt_zero.mpr pa)
  exact small l p q V (c := ⟨-t,-a,neg_lt_zero.mpr pt,neg_lt_zero.mpr pa⟩) u v

include hm in
theorem read_edge₂_of_tail (tail : Tendsto (fun e =>
    ∫ T in Ioi (1:ℝ), weightAt e T * Initial.endpoint l p q V 2 T) (𝓝[>] 0) (𝓝 0)) :
    Reads (fun c => extract l p q V.kernel c Sample.edge₂) 0 := by
  let E := fun c => extract l p q V.kernel c Sample.edge₂
  let F := fun c => initialMoment l p q V.kernel c 2
  let G := fun c : Cutoffs => upperMoment l p q V.kernel c.a c.ha 2 c.b
  let K := 8*((p:ℂ)*q*r)^2
  have hE : Regular E := regular_edge₂ l p q V.kernel
  have hF : Reads F 0 := Initial.initial_read l p q V hm tail
  have hG : Reads (fun c => K * F c + (-1)*E c) 0 := by
    constructor
    · intro e a he ha hs
      have eq (t : ℝ) : sampleAt (fun c => K * F c + (-1)*E c) a t =
          K*sampleAt F a t + (-1)*sampleAt E a t := by
        unfold sampleAt;split <;> simp
      simp only [eq,mul_add,mul_left_comm (weightAt e _) K,mul_left_comm (weightAt e _) (-1)]
      exact ((hF.1 e a he ha hs).const_mul K).add ((hE e a he ha hs).const_mul (-1))
    refine ⟨fun _ => 0,?_,tendsto_const_nhds⟩
    intro e he
    have t : Tendsto (fun a => K*observation G e a) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (future₂_zero l p q V hm e he).const_mul K
    apply t.congr
    intro a
    have eq (u : ℝ) : sampleAt (fun c => K * F c + (-1)*E c) a u = K*sampleAt G a u := by
      unfold sampleAt
      split
      · simp only [F,E,G,edge₂_eq,K]
        ring
      · simp
    simp only [observation,InIn.average,eq,mul_left_comm (weightAt e _) K,
      intervalIntegral.integral_const_mul]
    ring
  have h := (hF.scale K).add (hG.scale (-1))
  rw [mul_zero,mul_zero,add_zero] at h
  convert h using 1
  ext c : 1
  change E c = K * F c + (-1)*(K * F c + (-1)*E c)
  ring

end Clock.Bulk.SK
