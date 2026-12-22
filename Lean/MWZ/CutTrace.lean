module
public import MWZ.CutOrder
/-! A check on dropping the interior term before the last vertex integral.
It uses the actual two sources and holds for arbitrary homogeneous data. -/
open Complex Set Filter Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {j : Vec} (hj : 0 < mag j) (b : Bool)
def massSq := Δ p.m*(3-Δ p.m)
def differenceCoef := srcCoef p true false - (3-ix p.l)*srcCoef p true true/2

def totalG (t : ℝ) := (hard w p hj true false b).f t + (hard w p hj true true b).f t
def totalV (t : ℝ) := (hard w p hj true false b).v t + (hard w p hj true true b).v t

def combinedTrace (t : ℝ) :=
  let U := Dyson.leg (mag j) b
  let P := Bulk.power (ix p.l)
  (t:ℂ)*(totalG w p hj b t*U.v t - totalV w p hj b t*U.f t) -
    srcCoef p true true / 2 * P t * (U.f t)^2

lemma combined_eq (t : ℝ) :
    combinedTrace w p hj b t = traceAt w p hj true false b t + traceAt w p hj true true b t := by
  simp only [combinedTrace,totalG,totalV,traceAt,freq,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma total_first (t : ℝ) (ht : t < 0) :
    HasDerivAt (totalG w p hj b) (totalV w p hj b t) t :=
  ((hard w p hj true false b).first t ht).add ((hard w p hj true true b).first t ht)

lemma total_second (t : ℝ) (ht : t < 0) :
    let U := Dyson.leg (mag j) b
    let P := Bulk.power (ix p.l)
    let F := P t*(srcCoef p true false * U.f t - srcCoef p true true * t * U.v t)
    HasDerivAt (totalV w p hj b)
      ((F+2*t*totalV w p hj b t-potential (mag j) (Δ p.m) t*totalG w p hj b t)/(t:ℂ)^2) t := by
  apply (((hard w p hj true false b).second t ht).add
    ((hard w p hj true true b).second t ht)).congr_deriv
  simp only [source,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,vel,totalG,totalV,freq,
    ite_true,Bool.false_eq_true,ite_false]
  ring

set_option maxHeartbeats 1000000 in
theorem combined_deriv (t : ℝ) (ht : t < 0) :
    let U := Dyson.leg (mag j) b
    let P := Bulk.power (ix p.l)
    HasDerivAt (combinedTrace w p hj b)
      ((3*combinedTrace w p hj b t +
        (massSq p*totalG w p hj b t - differenceCoef p * (P t * U.f t))*U.f t)/(t:ℂ)) t := by
  let U := Dyson.leg (mag j) b
  have h : U.k = mag j := rfl
  have a := U.free.dd t ht
  rw [h] at a
  have u := U.free.d t ht
  have g := total_first w p hj b t ht
  have v := total_second w p hj b t ht
  have d := power_deriv (ix p.l) t ht
  have r := ((dreal t).mul ((g.mul a).sub (v.mul u))).sub
    ((d.const_mul (srcCoef p true true / 2)).mul (u.pow 2))
  apply r.congr_deriv
  have hn := ofReal_ne_zero.mpr ht.ne
  simp only [combinedTrace,massSq,differenceCoef,potential,U,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

include hj in
lemma never_zero (t : ℝ) : (Dyson.leg (mag j) b).f t ≠ 0 := by
  have k : 1+I*(mag j:ℂ)*(Dyson.branchSign b*t) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    cases b <;> simp [Dyson.branchSign]
  have z := ofReal_ne_zero.mpr hj.ne'
  exact mul_ne_zero k (mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 3 z))) (Complex.exp_ne_zero _))

theorem source_test {t : ℝ} (ht : t < 0)
    (zero : ∀ᶠ x in 𝓝 t, combinedTrace w p hj b x = 0) :
    ix p.l * differenceCoef p + massSq p * (srcCoef p true true / 2) = 0 := by
  let U := Dyson.leg (mag j) b
  let P := Bulk.power (ix p.l)
  have rel : (fun x => massSq p * totalG w p hj b x) =ᶠ[𝓝 t]
      (fun x => differenceCoef p * (P x * U.f x)) := by
    filter_upwards [zero.eventually_nhds,gt_mem_nhds ht] with x hx hn
    have d := combined_deriv w p hj b x hn
    have e := ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hx).unique d
    rw [hx.self_of_nhds,mul_zero,zero_add] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right
      (ofReal_ne_zero.mpr hn.ne))).resolve_right (never_zero hj b x))
  have f := rel.self_of_nhds
  have k := ((total_first w p hj b t ht).const_mul (massSq p)).unique
    ((((power_deriv (ix p.l) t ht).mul (U.free.d t ht)).const_mul (differenceCoef p)).congr_of_eventuallyEq rel)
  have tt := zero.self_of_nhds
  change (t:ℂ)*(totalG w p hj b t*U.v t-totalV w p hj b t*U.f t) -
      srcCoef p true true/2*P t*(U.f t)^2 = 0 at tt
  have hP : P t ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'))
  have hU : U.f t ≠ 0 := never_zero hj b t
  have hn := ofReal_ne_zero.mpr ht.ne
  apply mul_right_cancel₀ (mul_ne_zero hP (pow_ne_zero 2 hU))
  change massSq p * totalV w p hj b t =
    differenceCoef p * ((ix p.l * P t / t)*U.f t + P t*U.v t) at k
  field_simp at k
  linear_combination (t:ℂ)*U.v t*f - U.f t*k - massSq p*tt

lemma model_test :
    ix p.l * differenceCoef p + massSq p * (srcCoef p true true / 2) =
      ↑p.l * ↑p.c * ↑p.α / (p.Λ:ℂ) := by
  have f : ((p.m:ℂ)^2+9/4-p.l^2+3*ix p.l) * p.BG = p.α :=
    mul_div_cancel₀ _ (bg_ne _ _)
  have z := congrArg (starRingEnd ℂ) f
  simp only [map_mul,map_add,map_sub,map_div₀,map_pow,map_ofNat,conj_ofReal,ix,conj_I] at z
  simp only [differenceCoef,massSq,srcCoef,Window.charge,Bool.false_eq_true,ite_true,ite_false,Δ,ix]
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring_nf
  linear_combination 4*(p.l:ℂ)*((p.c:ℂ)-1)*z

theorem local_obstruction {t : ℝ} (ht : t < 0)
    (ha : p.α ≠ 0) (hc : p.c ≠ 0) (hl : p.l ≠ 0) :
    ¬ ∀ᶠ x in 𝓝 t, traceAt w p hj true false b x + traceAt w p hj true true b x = 0 := by
  intro u
  have z := source_test w p hj b ht (u.mono fun x e => (combined_eq w p hj b x).trans e)
  rw [model_test] at z
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hl)
    (ofReal_ne_zero.mpr hc)) (ofReal_ne_zero.mpr ha)) (ofReal_ne_zero.mpr p.scale_pos.ne') z

theorem cannot_drop (s : ℝ) {t : ℝ} (ht : t < 0)
    (ha : p.α ≠ 0) (hc : p.c ≠ 0) (hl : p.l ≠ 0) :
    ¬ ∀ᶠ x in 𝓝 t, seam w p hj true false b s x + seam w p hj true true b s x = 0 := by
  have n : (p.m:ℂ)^2 + 9/4 ≠ 0 := by
    have nn := ofReal_ne_zero.mpr (show p.m^2+9/4 ≠ 0 by positivity)
    push_cast at nn
    exact nn
  have d := div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero n)
  intro h
  apply local_obstruction w p hj b ht ha hc hl
  filter_upwards [h,gt_mem_nhds ht] with x h hx
  rw [seam_eq w p hj _ _ _ _ hx,seam_eq w p hj _ _ _ _ hx,← mul_add] at h
  exact (mul_eq_zero.mp h).resolve_left d
end MWZ.Window.Split
