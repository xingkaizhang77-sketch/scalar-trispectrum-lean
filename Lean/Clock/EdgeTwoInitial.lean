module
public import Clock.Short
public import Clock.ShortMode
public import Clock.InitialEdge
/-! The second adjoint surface at the past cutoff. At fixed Abel
parameter the moving future endpoint can be removed under the mean.
Only the tail over T ≥ 1 remains in the final Abel limit. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

variable (l p q : ℝ) {r m s : ℝ} {u du : Wave}

private lemma edge_growth (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hm : m ≠ 0) (hs : |s|=1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 < T → ‖edge p q m s 2 u du (-T)‖ ≤ growth A T := by
  obtain ⟨K,hK,b⟩ := mode_growth hu bd hm
  let D := ‖Δ m+1‖
  let R := ‖(p:ℂ)+q‖
  let N := ‖extNorm p‖*‖extNorm q‖
  have hn : 0 ≤ N := by unfold N; positivity
  have hd : 0 ≤ D := norm_nonneg _
  have hr : 0 ≤ R := norm_nonneg _
  refine ⟨N*K*(D+R+2),by positivity,?_⟩
  intro T ht
  have nz := ofReal_ne_zero.mpr ht.ne'
  have eq : edge p q m s 2 u du (-T) =
      (T:ℂ)^(Δ m) * plane p s (extNorm p) (-T) * plane q s (extNorm q) (-T) *
      (H u T *(Δ m+1+I*((p:ℂ)+q)*s*T) + T*J u du T) := by
    have sq : (s:ℂ)^2=1 := by exact_mod_cast ((sq_abs s).symm.trans (by rw [hs,one_pow]))
    simp only [edge,power,neg_neg,ofReal_neg,mul_pow,sq,H,J,Nat.cast_ofNat]
    field_simp
    ring
  have pw : ‖(T:ℂ)^(Δ m)‖=T*Real.sqrt T := by
    rw [norm_cpow_eq_rpow_re_of_pos ht,Real.sqrt_eq_rpow,
      show (Δ m).re=1+(1:ℝ)/2 by norm_num [Δ,ix],Real.rpow_add ht,Real.rpow_one]
  have ph (k : ℝ) : ‖plane k s (extNorm k) (-T)‖=‖extNorm k‖ := by simp [plane,norm_exp]
  have h : ‖Δ m+1+I*((p:ℂ)+q)*s*T‖ ≤ D+R*T := by
    apply (norm_add_le _ _).trans
    simp [D,R,hs,abs_of_pos ht]
  rw [eq,norm_mul,norm_mul,norm_mul,pw,ph,ph]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  rw [norm_mul,norm_mul (T:ℂ),norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (b T ht).1 h (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (b T ht).2 ht.le)) (by positivity)).trans
  have le : T^2 ≤ 1+T^3 := by
    rcases le_total T 1 with a|a
    · linarith [show T^2 ≤ 1 by exact pow_le_one₀ ht.le a,show 0 ≤ T^3 by positivity]
    linarith [show T^2 ≤ T^3 by exact pow_le_pow_right₀ a (by norm_num)]
  calc
    _ = N*K*((D+1)*T^2+(R+1)*T^3) := by
      unfold N
      field_simp
      ring_nf
      rw [Real.sq_sqrt ht.le]
      ring
    _ ≤ N*K*((D+1)*(1+T^3)+(R+1)*(1+T^3)) := by gcongr; linarith
    _ = _ := by unfold growth;ring

private lemma edge_cont (s : ℝ) (hu : Free r (Δ m) u du) :
    ContinuousOn (fun T => edge p q m s 2 u du (-T)) (Ioi 0) := by
  intro t ht
  have tp := mem_Ioi.mp ht
  have h : ContinuousAt (fun y : ℝ => u (-y)) t :=
    (hu.d _ (neg_lt_zero.mpr tp)).continuousAt.comp (continuousAt_id.neg)
  have d : ContinuousAt (fun y : ℝ => du (-y)) t :=
    (hu.dd _ (neg_lt_zero.mpr tp)).continuousAt.comp (continuousAt_id.neg)
  have e : ContinuousAt (fun y : ℝ => (y:ℂ)^(Δ m)) t :=
    continuous_ofReal.continuousAt.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inl tp))
  apply ContinuousAt.continuousWithinAt
  have ph (k : ℝ) : ContinuousAt (fun y => plane k s (extNorm k) (-y)) t := by
    unfold plane;fun_prop
  simp only [edge,power,neg_neg]
  have c := continuous_ofReal.continuousAt.comp (continuousAt_id (x := t)).neg
  have n := ofReal_ne_zero.mpr (neg_ne_zero.mpr tp.ne')
  exact ((((e.mul ((continuousAt_const.mul c).pow 2)).mul (ph p)).mul (ph q)).mul
    ((h.mul (continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_const.mul c)))).sub (c.mul d))).div (c.pow 3) (pow_ne_zero 3 n)

variable (V : Vacuum r m) (hm : m ≠ 0)

def cut₂ (_ T b : ℝ) :=
  edge p q m (-1) 2 V.v V.dv (-T) * C l r V.u (-T) b -
  edge p q m 1 2 V.u V.du (-T) * C l r V.v (-T) b

include hm in
theorem cut₂_bounds : SurfaceBounds Set.univ (cut₂ l p q V) := by
  refine ⟨?_,?_,?_⟩
  · intro x b hb
    have u := edge_cont p q (-1) V.negative
    have v := edge_cont p q 1 V.free
    simp only [ofReal_neg,ofReal_one] at u v
    exact (u.mul (fun _ ht => (time_deriv l V.free V.posData hm ht hb).continuousAt.continuousWithinAt)).sub
      (v.mul (fun _ ht => (time_deriv l V.negative V.negData hm ht hb).continuousAt.continuousWithinAt))
  · obtain ⟨A,hA,a⟩ := edge_growth p q V.negative V.negData hm (by norm_num)
    obtain ⟨B,hB,b⟩ := edge_growth p q V.free V.posData hm (by norm_num)
    simp only [ofReal_neg,ofReal_one] at a b
    have hm' (w : Wave) : 0 ≤ mass l r w := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨A*mass l r V.u+B*mass l r V.v,
      add_nonneg (mul_nonneg hA (hm' _)) (mul_nonneg hB (hm' _)),?_⟩
    intro x _ t i ht hi
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul (a t ht) (bound l V.free V.posData hm (neg_lt_zero.mpr ht) hi)
      (norm_nonneg _) (by unfold growth; positivity))
      (mul_le_mul (b t ht) (bound l V.negative V.negData hm (neg_lt_zero.mpr ht) hi)
      (norm_nonneg _) (by unfold growth; positivity))).trans
    unfold growth
    exact le_of_eq (by ring)
  · intro t ht
    let F := (𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Set.univ : Set ℝ)
    have hF : Tendsto (fun z : ℝ × ℝ => -z.1) F future := by
      have e : Tendsto Prod.fst F (𝓝[>] (0:ℝ)) := tendsto_fst
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (e.mono_right nhdsWithin_le_nhds).neg
      filter_upwards [e.eventually self_mem_nhdsWithin] with z hz
      exact neg_lt_zero.mpr hz
    have u := ((future_limit l V.free V.posData hm (neg_lt_zero.mpr ht)).comp hF).const_mul
      (edge p q m (-1) 2 V.v V.dv (-t))
    have v := ((future_limit l V.negative V.negData hm (neg_lt_zero.mpr ht)).comp hF).const_mul
      (edge p q m 1 2 V.u V.du (-t))
    have g := (u.sub v).const_sub (cut₂ l p q V 0 t 0)
    change Tendsto _ _ (𝓝 (cut₂ l p q V 0 t 0-cut₂ l p q V 0 t 0)) at g
    rw [sub_self] at g
    exact g

include hm in
theorem initial_read (tail : Tendsto (fun e =>
    ∫ T in Ioi (1:ℝ), weightAt e T * endpoint l p q V 2 T) (𝓝[>] 0) (𝓝 0)) :
    Reads (fun c => initialMoment l p q V.kernel c 2) 0 := by
  have eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
      sampleAt (fun c => initialMoment l p q V.kernel c 2) a t = cut₂ l p q V 0 t (-a) := by
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩,initialMoment_eq]
    rfl
  have b := cut₂_bounds l p q V hm
  constructor
  · intro e a _ ha hs
    have c := (b.cont 0 (-a) (neg_nonpos.mpr ha.le)).mono
      (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => pos ha hs ht)
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      (c.congr fun _ ht => eq ha (pos ha hs ht))).intervalIntegrable
  obtain ⟨J,hj,h⟩ := b.means
  refine ⟨fun e => J e 0,?_,?_⟩
  · intro e he
    apply ((hj e he).tendsto_at (mem_univ 0)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha hs
    exact (average_ext e a ha hs fun _ ht => eq ha ht).symm
  · have j := (h.tendsto_at (mem_univ 0)).add tail
    simpa only [zero_add,cut₂,endpoint,sub_add_cancel] using j

end Clock.Bulk.SK.Initial
