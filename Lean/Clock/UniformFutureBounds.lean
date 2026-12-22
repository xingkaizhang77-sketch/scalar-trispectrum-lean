module
public import Clock.UniformFutureTerm
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-! Uniform bounds on the two junction data as the past cutoff recedes. -/
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private lemma past_int :
    IntegrableAtFilter (fun x : ℝ => (x^2)⁻¹) atBot volume := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg).mpr (integrableOn_Ioi_rpow_of_lt
      (show (-2:ℝ)< -1 by norm_num) (show (0:ℝ)<1 by norm_num))
  refine ⟨Iio (-1), Iio_mem_atBot _,?_⟩
  apply (h.mono_set (s := Iio (-1)) (fun x hx => by
    change 1 < -x
    linarith [mem_Iio.mp hx])).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change (-x)^(-2:ℝ) = _
  rw [Real.rpow_neg (by linarith [mem_Iio.mp hx]),Real.rpow_two,neg_sq]

private lemma early {u du : Wave} {r m s : ℝ} (l : ℝ) (d : ℂ) (hd : d^2=1)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) :
    IntegrableOn (density u (phaseSource l r d hd)) (Iic (-1)) := by
  have reg : Bulk.Reg (phaseSource l r d hd) :=
    ccharge ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l m) (external r d hd)
  apply ((density_cont hu reg).mono
    (Iic_subset_Iio.mpr (show (-1:ℝ) < 0 by norm_num))).locallyIntegrableOn
      measurableSet_Iic |>.integrableOn_of_isBigO_atBot _ past_int
  have sq : (fun x : ℝ => ((x:ℂ)^2)⁻¹) =O[atBot] (fun x : ℝ => (x^2)⁻¹) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  have f : pastBound (fun x : ℝ => phaseSource l r d hd x / x) := by
    have h : pastBound (fun x : ℝ => (external r d hd).f x / x) := by
      obtain ⟨k,e⟩ : ∃ k : ℝ, d = (k:ℂ) := by
        rcases sq_eq_one_iff.mp hd with e|e
        · exact ⟨1,by simpa using e⟩
        · exact ⟨-1,by simpa using e⟩
      subst d
      exact (light_incoming r k (extNorm r) hd).1
    obtain ⟨K,hK⟩ := h.bound
    apply IsBigO.of_bound K
    filter_upwards [eventually_lt_atBot 0,hK] with x hx hk
    have w : ‖power (ix l) x‖=1 := by
      rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
      simp [ix]
    simpa only [phaseSource,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,norm_div,norm_mul,
      w,norm_neg,norm_I,one_mul] using hk
  have h := (bd.incoming.1.mul f).mul sq
  simp only [one_mul] at h
  apply h.congr_left
  intro x
  unfold density
  ring

private def BoundedWindow (f : ℝ → Wave) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, a ≤ b → -1 ≤ b → b < 0 → ‖f a b‖ ≤ K

private lemma BoundedWindow.sub {f g : ℝ → Wave} (h : BoundedWindow f) (k : BoundedWindow g) :
    BoundedWindow (fun a => f a - g a) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨D,hD,v⟩ := k
  exact ⟨_,add_nonneg hC hD, fun a b e s t =>
    (norm_sub_le _ _).trans (add_le_add (u a b e s t) (v a b e s t))⟩

private lemma turns {u v F : Wave} (hu : Controlled (-1) u) (hv : Controlled (-1) v)
    (hf : BoundedSource (-1) F) (h : Bulk.Reg (density v F))
    (hi : IntegrableOn (density v F) (Iic (-1))) :
    BoundedWindow (fun a => turn a u v F) := by
  obtain ⟨A,hA,hu⟩ := hu
  let w : Wave := fun x => (Real.sqrt ((-x)^3) : ℂ)
  have hw : Controlled (-1) w :=
    ⟨1,one_pos.le,fun x _ _ => by simp [w,abs_of_nonneg (Real.sqrt_nonneg _)]⟩
  obtain ⟨B,hB,vb⟩ := turn_bound hw hv hf
  let g := density v F
  let C := ∫ x in Iic (-1), ‖g x‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have ctl {b : ℝ} (hb : b < 0) (h1 : -1 ≤ b) :
      Real.sqrt ((-b)^3)*‖∫ x in (-1)..b, g x‖ ≤ B := by
    simpa [turn,w,norm_mul,abs_of_nonneg (Real.sqrt_nonneg _),g] using vb b h1 hb
  refine ⟨A*(C+B+B),by positivity,?_⟩
  intro a b ab h1 hb
  have ha := ab.trans_lt hb
  have it {x y : ℝ} (hx : x < 0) (hy : y < 0) :
      IntervalIntegrable g volume x y := (h.mono (negInterval hx hy)).intervalIntegrable
  change ‖turn a u v F b‖ ≤ _
  rw [turn,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hu b h1 hb) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  change Real.sqrt ((-b)^3)*‖∫ x in a..b, g x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (it ha (by norm_num : (-1:ℝ)<0))
    (it (by norm_num : (-1:ℝ)<0) hb)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  refine add_le_add ?_ (ctl hb h1)
  rcases le_total a (-1) with h2|h2
  · have x : Real.sqrt ((-b)^3) ≤ 1 := by
      apply Real.sqrt_le_one.mpr
      exact pow_le_one₀ (neg_pos.mpr hb).le (by linarith)
    apply le_trans _ (le_add_of_nonneg_right hB)
    apply (mul_le_of_le_one_left (norm_nonneg _) x).trans
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    rw [uIoc_of_le h2]
    exact setIntegral_mono_set hi.norm (.of_forall fun _ => norm_nonneg _) (ae_of_all _ fun _ ht => ht.2)
  · rw [intervalIntegral.integral_symm,norm_neg]
    apply le_trans _ (le_add_of_nonneg_left hC)
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (pow_le_pow_left₀ (neg_pos.mpr hb).le (neg_le_neg ab) 3)) (norm_nonneg _)).trans (ctl ha h2)

variable (l : ℝ) {r m : ℝ} (L : Kernel r (Δ m))

def fieldAt (a : ℝ) :=
  junction L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
    a L.u L.v

def momentumAt (a : ℝ) :=
  logDeriv (junction L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
    a L.du L.dv)

lemma regular_source (r : ℝ) (s : ℂ) (h : s^2=1) :
    Bulk.Reg (phaseSource l r s h) :=
  ccharge ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l 0) (external r s h)


theorem junction_uniform (V : Vacuum r m) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ, a ≤ b → -1 ≤ b → b < 0 →
      ‖fieldAt l V.kernel a b‖ ≤ B ∧ ‖momentumAt l V.kernel a b‖ ≤ B := by
  obtain ⟨hu,hdu⟩ := free_control V.free hm (-1)
  obtain ⟨hv,hdv⟩ := free_control V.negative hm (-1)
  have u {f : Wave} (h : Controlled (-1) f) :=
    turns h hv (bounded_charge (-1) l r (-1) (by norm_num))
      (density_cont V.negative (regular_source l r (-1) (by norm_num)))
      (early l (-1) (by norm_num) V.negative V.negData)
  have v {f : Wave} (h : Controlled (-1) f) :=
    turns h hu (bounded_charge (-1) l r 1 (by norm_num))
      (density_cont V.free (regular_source l r 1 (by norm_num)))
      (early l 1 (by norm_num) V.free V.posData)
  obtain ⟨A,hA,f⟩ := (u hu).sub (v hv)
  obtain ⟨B,hB,g⟩ := (u hdu).sub (v hdv)
  refine ⟨A+B, add_nonneg hA hB,?_⟩
  intro a b ab h1 hb
  refine ⟨(f a b ab h1 hb).trans (le_add_of_nonneg_right hB),?_⟩
  apply le_trans _ (le_add_of_nonneg_left hA)
  refine le_trans (le_of_eq ?_) (g a b ab h1 hb)
  apply congrArg norm
  simp only [momentumAt,logDeriv,junction,turn,Pi.sub_apply,Vacuum.kernel]
  ring
end Clock.Bulk.SK
