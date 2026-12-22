module
public import Clock.SoftRetardedLate

/-! The two finite parts are conjugate under λ ↦ −λ. This reduces the
comparison with Mellin continuation to one signed-frequency integral. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD

variable {k m : ℝ} (H : Vacuum k m) (l : ℝ)

private lemma phase_flip {t : ℝ} (ht : t ≤ 0) :
    conj (power (ix (- -l)) t) = power (ix (-l)) t := by
  simp only [power,neg_neg]
  rw [show ix (-l) = conj (ix l) by simp [ix],cpow_conj _ _
    (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht)]; exact Real.pi_ne_zero.symm),conj_ofReal]

private lemma bare_flip {t : ℝ} (ht : t ≤ 0) :
    conj (Fminus (k := k) (-l) t) = -Fplus (k := k) l t := by
  simp only [Fminus,Fplus,bareSource,source,map_mul,show conj (power (ix l) t) = power (ix (-l)) t by simpa only [neg_neg] using phase_flip l ht,zero_mul,add_zero,
    external,light,plane,extNorm,conj_I,map_add,map_one,map_div₀,map_pow,map_ofNat,conj_ofReal,
    ← exp_conj,map_neg,neg_neg,mul_one,one_mul,neg_one_mul]
  ring_nf

private lemma weight_flip :
    conj (weight (- -l) m I (extNorm k)) = -weight (-l) m I (extNorm k) := by
  simp [weight,extNorm,ix,map_ofNat]
  ring_nf

private lemma force_flip {t : ℝ} (ht : t ≤ 0) :
    conj (forcing k (- -l) m I (extNorm k) t) = -forcing k (-l) m I (extNorm k) t := by
  simp only [forcing,map_mul,map_add,weight_flip,phase_flip l ht,map_pow,conj_ofReal,conj_I]
  simp [extNorm,map_ofNat]
  ring

private lemma flux_flip :
    bracket (vacuumPart (k := k) (m := m) l) H.v H.dv (-1) =
    -I*conj (bracket (vacuumPart (k := k) (m := m) (-l)) H.u H.du (-1)) := by
  simp only [bracket,vacuumPart,particular,localTerm,map_div₀,map_mul,map_pow,map_sub,
    conj_ofReal,phase_flip l (neg_one_lt_zero.le),weight_flip,Vacuum.v,Vacuum.dv,
    show conj (ix (- -l)) = ix (-l) by simp [ix]]
  ring

theorem moments_conj : outgoingMoment H l = conj (incomingMoment H (-l)) := by
  have a : past (-1) H.v (Fplus (k := k) l) =
      -I*conj (past (-1) H.u (Fminus (k := k) (-l))) := by
    unfold past
    rw [← integral_conj,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h := neg_nonpos.mpr ((by norm_num : (0:ℝ) ≤ - -1).trans (mem_Ioi.mp ht).le)
    simp only [density,Vacuum.v,map_div₀,map_mul,map_pow,conj_ofReal,bare_flip l h]
    ring
  have b : coeff (vacuumPart (k := k) (m := m) l) (-1) 0 H.v H.dv (Fplus (k := k) l) =
      -I*conj (coeff (vacuumPart (k := k) (m := m) (-l)) (-1) 0 H.u H.du
        (Fminus (k := k) (-l))) := by
    rw [coeff,coeff,map_sub,mul_sub,flux_flip,intervalIntegral.integral_of_le neg_one_lt_zero.le,
      intervalIntegral.integral_of_le neg_one_lt_zero.le,← integral_conj,← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [density,Vacuum.v,map_div₀,map_mul,map_pow,conj_ofReal,Pi.sub_apply,
      map_sub,bare_flip l ht.2,force_flip l ht.2]
    ring
  rw [outgoingMoment,incomingMoment,a,b,map_mul,map_add,map_neg,conj_I]
  ring

private lemma flip_a : conj (BD.a l) = BD.a (-l) := by
  simp [BD.a,ix,map_ofNat]

private lemma ray_flip : conj (BD.ray (-l) m 1) = BD.ray l m (-1) := by
  have p : (2:ℂ).arg ≠ Real.pi := by
    rw [← ofReal_ofNat,arg_ofReal_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.pi_ne_zero.symm
  have e (z : ℂ) : conj ((2:ℂ)^z) = (2:ℂ)^(conj z) := by
    rw [cpow_conj _ _ p,map_ofNat]
  rw [BD.ray,BD.ray,BD.cont,BD.cont,
    BD.mellin (by norm_num [BD.a,ix] : 0 < (BD.a (-l)+2).re),
    BD.mellin (by norm_num [BD.a,ix] : 0 < (BD.a l+2).re)]
  simp only [S,denom,map_div₀,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,
    conj_ofReal,flip_a,neg_neg,← exp_conj,← Gamma_conj,e,
    show conj (ix m) = -ix m by simp [ix],ofReal_neg]
  ring_nf

/-- Comparison with the physical real-time finite part now requires
one radial identity, applied at both signs of λ. -/
def momentAgreement (H : Vacuum k m) (l : ℝ) : Prop :=
  incomingMoment H l = (k:ℂ)^(BD.a (-l))*BD.ray l m 1

theorem amplitudes (hl : 0 < l) (p : momentAgreement H l) (q : momentAgreement H (-l))
    (y : ℝ) : greenMix H l y = (k:ℂ)^(BD.a (-l))*BD.g l m y := by
  apply greenMix_eq H l hl p _ y
  unfold momentAgreement at q
  rw [moments_conj,q,map_mul,ray_flip,neg_neg,← flip_a,cpow_conj _ _
    (by rw [arg_ofReal_of_nonneg H.pos.le]; exact Real.pi_ne_zero.symm),conj_ofReal]

end Clock.Bulk.SoftRetarded
