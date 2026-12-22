module
public import Clock.Match
/-! Individual complex multipliers of the single-soft signal. Set the
common (d) factor to unity by linearity, even if the soft prefactor vanishes. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

def pieces (d t z H : ℂ) : Bulk.Four :=
  let j := -d*(z+t)/(z-t)
  let m := 2*d*t/z
  let k := 2*d^2*t^2/(z*(z-t))
  (1, m/2*(3+j), d*(3*(1-d)+j)-(1-d)*d*z*H,
    2*d*k+(1-d)*d^2*t^2/z*H)

lemma at_scale (α c l m n : ℝ) (ha : α ≠ 0) (hn : 0 < n) (X : ℂ) :
    routed α c (n*l) (n*m) (-(n*m)) 1 X =
      pieces (↑(1-c:ℝ)) (ix l) (3/2*(n⁻¹:ℝ)-ix m) (n*X) := by
  obtain ⟨hz,ht,hh,_⟩ := dictionary α (n*l) (n*m) (-(n*m)) ha (neg_sq _)
  obtain ⟨h₁,h₂⟩ := raw_factors (↑(1-c:ℝ)) hz ht hh
  have hn' := ofReal_ne_zero.mpr hn.ne'
  have e : Δ (-(n*m)) = (n:ℂ)*(3/2*(n⁻¹:ℝ)-ix m) := by
    simp only [Δ,ix,ofReal_neg,ofReal_mul,ofReal_inv]
    field_simp
    ring
  unfold routed
  rw [Bulk.route_eq _ _ _ _ _ _ _ (show ix (n*l) = ↑(n*l:ℝ)*I by rfl) hh,h₁,h₂]
  rw [e,show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  generalize (3/2:ℂ)*(n⁻¹:ℝ)-ix m = z
  simp only [pieces,Clock.M,← mul_sub,← mul_add,mul_one,Prod.mk.injEq,div_eq_mul_inv,
    mul_inv,mul_pow]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp

def targets (c l m r t u : ℝ) : Bulk.Four :=
  (1,TeX.weight_b c l m,TeX.weight_e c l m r t u,TeX.weight_c c l m r t u)

lemma at_limit (c l m r t u : ℝ) (hm : 0 < m) (hl : m < l)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1) :
    pieces (↑(1-c:ℝ)) (ix l) (-ix m) (2*ix (response l m r t u)) =
    targets c l m r t u := by
  obtain ⟨hr,hb⟩ := responses l m r t u hl hm ar at' au
  have hA : A l m r t u = (3-2*m*B l m r t u)/(l-m) :=
    (eq_div_iff (sub_pos.mpr hl).ne').mpr (by linarith)
  rw [hr]
  change _ = (((1:ℂ), ↑(TeX.weight_b c l m),
    ↑((1-c)*(l-m)*((1-c)/(l+m)+c*A l m r t u)),
    ↑((2*(1-c)^2*l^2/m)*(2*(1-c)/(l+m)+c*B l m r t u) : ℝ)) : Bulk.Four)
  rw [hA]
  simp only [pieces,TeX.weight_b,ix,Prod.mk.injEq]
  push_cast
  have hn : (l:ℂ)+m ≠ 0 := by exact_mod_cast (show l+m ≠ 0 by linarith)
  have he : (l:ℂ)-m ≠ 0 := by exact_mod_cast (sub_pos.mpr hl).ne'
  have hm' := ofReal_ne_zero.mpr hm.ne'
  rw [show -((m:ℂ)*I)-l*I = -(((l:ℂ)+m)*I) by ring]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp <;> ring_nf <;> simp [I_sq] <;> ring

/-- (3.42), (3.44), (3.45) as separate signed leading coefficients,
before summing or taking the squared modulus. -/
theorem individual (α c l m r t u : ℝ) (H : Wave) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1) (hH : Response l m r t u H) :
    Tendsto (fun n : ℝ => routed α c (n*l) (n*m) (-(n*m)) 1
      (H n/Q (n*l-n*m) r t u)) atTop (𝓝 (targets c l m r t u)) := by
  unfold Response at hH
  have hz : Tendsto (fun n : ℝ => (3/2:ℂ)*(n⁻¹:ℝ)-ix m) atTop (𝓝 (-ix m)) := by
    simpa using ((continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul (3/2:ℂ)).sub_const (ix m)
  have hn : -ix m ≠ 0 := by
    intro e
    have := congrArg im e
    simp [ix,hm.ne'] at this
  have hd : -ix m - ix l ≠ 0 := by
    intro e
    have := congrArg im e
    simp [ix] at this
    linarith
  have hc : ContinuousAt (fun p : ℂ × ℂ => pieces (↑(1-c:ℝ)) (ix l) p.1 p.2)
      (-ix m,2*ix (response l m r t u)) := by
    unfold pieces
    fun_prop (disch := first | exact hn | exact hd | exact mul_ne_zero hn hd)
  rw [← at_limit c l m r t u hm hl ar at' au]
  apply (hc.tendsto.comp (hz.prodMk_nhds hH)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn' using (at_scale α c l m n ha hn' _).symm

def hardPieces (d t z : ℂ) : Bulk.Four :=
  (1,-d*(z+t)/(z-t),2*d*t/z,2*d^2*t^2/(z*(z-t)))

def hardTargets (c l m : ℝ) : Bulk.Four :=
  (1,TeX.hard_C c l m,TeX.hard_M c l m,TeX.hard_N c l m)

lemma hard_limit (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => rules α c (n*l) (n*m) (-(n*m))) atTop
      (𝓝 (hardTargets c l m)) := by
  have hz : Tendsto (fun n : ℝ => (3/2:ℂ)*(n⁻¹:ℝ)-ix m) atTop (𝓝 (-ix m)) := by
    simpa using ((continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul (3/2:ℂ)).sub_const (ix m)
  have hn : -ix m ≠ 0 := by
    intro e
    have := congrArg im e
    simp [ix,hm.ne'] at this
  have hd : -ix m - ix l ≠ 0 := by
    intro e
    have := congrArg im e
    simp [ix] at this
    linarith
  have hc : ContinuousAt (hardPieces (↑(1-c:ℝ)) (ix l)) (-ix m) := by
    unfold hardPieces
    fun_prop (disch := first | exact hn | exact hd | exact mul_ne_zero hn hd)
  have e : hardPieces (↑(1-c:ℝ)) (ix l) (-ix m) = hardTargets c l m := by
    simp only [hardPieces,hardTargets,TeX.hard_C,TeX.hard_M,TeX.hard_N,ix,Prod.mk.injEq]
    push_cast
    have hp : (l:ℂ)+m ≠ 0 := by exact_mod_cast (show l+m ≠ 0 by linarith)
    have hm' := ofReal_ne_zero.mpr hm.ne'
    rw [show -((m:ℂ)*I)-l*I = -(((l:ℂ)+m)*I) by ring]
    refine ⟨trivial,?_,?_,?_⟩ <;> field_simp; ring
  rw [← e]
  apply (hc.tendsto.comp hz).congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  obtain ⟨hz',ht,hh,_⟩ := dictionary α (n*l) (n*m) (-(n*m)) ha (neg_sq _)
  obtain ⟨h₁,h₂⟩ := raw_factors (↑(1-c:ℝ)) hz' ht hh
  have hn' := ofReal_ne_zero.mpr h.ne'
  have a : Δ (-(n*m)) = (n:ℂ)*(3/2*(n⁻¹:ℝ)-ix m) := by
    simp only [Δ,ix,ofReal_neg,ofReal_mul,ofReal_inv]
    field_simp
    ring
  rw [vertices_match,h₁,h₂,a,show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  simp only [Function.comp_apply,hardPieces,Clock.M,← mul_sub,← mul_add,Prod.mk.injEq,
    div_eq_mul_inv,mul_inv,mul_pow]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp

open scoped ComplexConjugate in
def channels (x : Bulk.Four) :=
  let a := x.1+x.2.1
  let b := x.2.2.1+x.2.2.2
  (a,b,a*conj a,a*conj b+b*conj a,b*conj b)

/-- Squeezed classes (a,b) and the collapsed local classes (a,b,c)
with their common factors stripped. -/
def PairLimits (α c l m : ℝ) : Prop :=
  let f := fun n : ℝ => rules α c (n*l) (n*m) (-(n*m))
  let a := direct (1-c) l m
  let b := mixed (1-c) l m
  Tendsto f atTop (𝓝 (hardTargets c l m)) ∧
    Tendsto (fun n => channels (f n)) atTop
      (𝓝 ((a,b,a^2,2*a*b,b^2) : ℂ × ℂ × ℂ × ℂ × ℂ))

lemma pair_limits (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    PairLimits α c l m := by
  have h := hard_limit α c l m ha hm hl
  have hc : Continuous channels := by unfold channels;fun_prop
  refine ⟨h,?_⟩
  have e := (hc.tendsto _).comp h
  convert e using 2 <;> try rfl
  simp only [channels,hardTargets,direct,mixed,TeX.hard_C,TeX.hard_M,TeX.hard_N]
  push_cast
  simp only [map_add,map_one,map_div₀,map_sub,map_mul,map_neg,map_pow,map_ofNat,conj_ofReal,
    Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩
end Clock.Paper
