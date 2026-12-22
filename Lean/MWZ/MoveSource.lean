module
public import MWZ.MoveBracket
import all MWZ.CutTurn
/-! Exact frequency shift at the *moving* initial end of the hard
convolution. No division by a coupling or by the chemical potential. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moving
open Clock.InIn MWZ.Window MWZ.Window.Split
variable (p : Model) (r : ℝ) (q y : Bool) (m : ℝ)
def W (q y : Bool) :=
  if y then Window.charge q (-I*(1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)) else 0
def D (q y : Bool) (m : ℝ) :=
  I*((if y then 0 else srcCoef p q y) - W p q y * E m (Split.freq p q))

def coeff (q y : Bool) (m : ℝ) (u du : Wave) (T b : ℝ) :=
  let L := Split.freq p q
  D p q y m * Initial.C L r u (-T) b +
    W p q y * (pairEdge L r u du b - pairEdge L r u du (-T))

def integr (u : Wave) (x : ℝ) :=
  density u (source p r q y true) x - density u (source p r q y false) x

lemma opening (u : Wave) (x : ℝ) :
    integr p r q y u x =
      D p q y m * Initial.integrand (Split.freq p q) r u x +
      W p q y * (density u (push m (Split.freq p q) (external r (-1) (by norm_num))) x -
      density u (push m (Split.freq p q) (external r 1 (by norm_num))) x) := by
  cases y <;> cases q <;>
    simp only [integr,Split.source,Initial.integrand,density,D,W,srcCoef,Initial.source,phaseSource,
      push,show Dyson.leg r true = external r (-1) (by norm_num) from rfl,show Dyson.leg r false = external r 1 (by norm_num) from rfl,Split.freq,Window.charge,ix,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.mul_apply,Bool.false_eq_true,ite_true,ite_false,map_mul,map_div₀,
      map_sub,map_one,ofReal_neg,map_neg,map_ofNat,conj_I,conj_ofReal,starRingEnd_self_apply] <;>
    ring_nf <;> simp only [I_sq,show I^3 = -I from by rw [pow_succ,I_sq,neg_one_mul]] <;> ring

variable {r m : ℝ} {u du : Wave} {s : ℝ}

lemma reg (hu : Free r (Δ m) u du) : Bulk.Reg (integr p r q y u) :=
  (density_cont hu (Split.regular p _ _ _ true)).sub (density_cont hu (Split.regular p _ _ _ false))

theorem coeff_eq (hu : Free r (Δ m) u du) {T b : ℝ} (ht : 0 < T) (hb : b < 0) :
    coeff p r q y m u du T b = ∫ x in (-T)..b, integr p r q y u x := by
  let l := Split.freq p q
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  have ha := neg_lt_zero.mpr ht
  have i (A : Leg) (h : A.k = r) :
      IntervalIntegrable (density u (push m l A)) volume (-T) b :=
    ((density_cont hu (pushed m l A).cf).mono (negInterval ha hb)).intervalIntegrable
  have j := ((Initial.integrand_cont l hu).mono (negInterval ha hb)).intervalIntegrable (μ := volume)
  simp_rw [opening p r q y m]
  rw [intervalIntegral.integral_add (j.const_mul _) (((i U rfl).sub (i V rfl)).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (i U rfl) (i V rfl),
      bracket_diff (pushed m l U) hu _ _ ha hb,bracket_diff (pushed m l V) hu _ _ ha hb]
  simp only [coeff,Initial.C,bracket,pairEdge,earlyBracket,pushed,Cutoffs.window,rate,
    Pi.mul_apply,l,U,V]
  ring

theorem coeff_diff (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    {T : ℝ} (ht : 0 < T) :
    HasDerivAt (fun t => coeff p r q y m u du t 0) (integr p r q y u (-T)) T := by
  have h := reg p q y hu
  have v := neg_lt_zero.mpr ht
  have v1 : (-1:ℝ) < 0 := by norm_num
  have a := intervalIntegral.integral_hasDerivAt_left
    ((h.mono (negInterval v v1)).intervalIntegrable (μ := volume))
    (h.stronglyMeasurableAtFilter isOpen_Iio _ v) (h.continuousAt (Iio_mem_nhds v))
  have g := (a.scomp T (hasDerivAt_id' T).neg).add_const
    (D p q y m * Initial.C (Split.freq p q) r u (-1) 0 -
    W p q y * pairEdge (Split.freq p q) r u du (-1))
  apply (g.congr_deriv (by simp)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with t hx
  change 0 < t at hx
  simp only [Function.comp_apply,← coeff_eq p q y hu hx v1]
  have H := Initial.integrable (Split.freq p q) hu bd hm
  have c : Initial.C (Split.freq p q) r u (-t) 0 =
      Initial.C (Split.freq p q) r u (-t) (-1) + Initial.C (Split.freq p q) r u (-1) 0 := by
    unfold Initial.C
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact ((Initial.integrand_cont _ hu).mono (negInterval (neg_lt_zero.mpr hx) v1)).intervalIntegrable
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le v1.le).mpr (H.mono_set fun _ h => h.2)
  simp only [coeff,edge_at_zero,c]
  ring

lemma rate_source (bd : BDData r s u du) :
    (fun t => integr p r q y u (-t)) =O[atTop] (fun t : ℝ => t⁻¹) := by
  have a (b : Bool) :
      (fun t : ℝ => density u (source p r q y b) (-t)) =O[atTop] fun t : ℝ => t⁻¹ := by
    have hz := bd.incoming.1.mul (source_ok p r q y b).past
    simp only [one_mul] at hz
    have H := hz.comp_tendsto tendsto_neg_atTop_atBot
    have i : (fun t : ℝ => ((↑(-t:ℝ):ℂ))⁻¹) =O[atTop] fun t : ℝ => t⁻¹ := by
      apply IsBigO.of_bound 1
      exact .of_forall fun _ => by simp
    have z := H.mul i
    simp only [Function.comp_apply,one_mul] at z
    apply z.congr_left
    intro x
    unfold density
    ring
  exact (a true).sub (a false)

theorem moving_coeff (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    Modulation (coeff p r q y m u du) := by
  let l := Split.freq p q
  constructor
  · intro b hb
    have z := pair_cont l hu
    exact (continuousOn_const.mul
      (show ContinuousOn (fun t => Initial.C l r u (-t) b) (Ioi 0) from fun _ ht =>
        (Initial.time_deriv l hu bd hm ht hb).continuousAt.continuousWithinAt)).add
        (continuousOn_const.mul (continuousOn_const.sub
          (z.comp continuous_neg.continuousOn fun _ h => neg_lt_zero.mpr h)))
  · obtain ⟨K,k,h⟩ := edge_bounded l hu bd hm
    refine ⟨‖D p q y m‖ * Initial.mass l r u + ‖W p q y‖ * (K+K),?_,?_⟩
    · have n : 0 ≤ Initial.mass l r u := integral_nonneg fun _ => norm_nonneg _
      positivity
    intro t b ht hb
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Initial.bound l hu bd hm (neg_lt_zero.mpr ht) hb)
      (norm_nonneg _)) (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (h _ hb) (h _ (neg_nonpos.mpr ht.le)))) (norm_nonneg _))
  · intro t ht
    simp only [coeff,edge_at_zero]
    exact ((Initial.future_limit l hu bd hm (neg_lt_zero.mpr ht)).const_mul _).add
      (((end_edge l hu hm).sub_const _).const_mul _)
  · rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_zero]
    exact ⟨fun t ht => (coeff_diff p q y hu bd hm ht).differentiableAt.differentiableWithinAt,
      by simp,((reg p q y hu).comp continuous_neg.continuousOn
      (fun _ h => neg_lt_zero.mpr h)).congr fun _ ht => (coeff_diff p q y hu bd hm ht).deriv⟩
  · apply (rate_source p q y bd).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (coeff_diff p q y hu bd hm ht).deriv.symm
end MWZ.Moving
