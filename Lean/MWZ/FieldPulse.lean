module
public import MWZ.FieldEnd
import all Clock.ShortSurface
import all Clock.InitialAlgebra
/-! Abel reading of a derivative pulse modulated by the moving, absolutely
convergent part of a mixed leg. A merely bounded modulation is insufficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open Initial MWZ.Moving MWZ.Original.Bridge.Past
variable {r m s : ℝ} {u du : Wave} {f : ℝ → Wave}

lemma pulse_bound (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ‖pulse m r s u t‖ ≤ Initial.growth K t := by
  obtain ⟨K,hK,U⟩ := mode_growth hu bd hm
  refine ⟨K,hK,fun t ht => ?_⟩
  have pw : ‖(t:ℂ)^(Δ m)‖=t*Real.sqrt t := by
    rw [norm_cpow_eq_rpow_re_of_pos ht,Real.sqrt_eq_rpow,
      show (Δ m).re=1+(1:ℝ)/2 by norm_num [Δ,ix],Real.rpow_add ht,Real.rpow_one]
  have ee : ‖exp (I*r*s*t)‖ = 1 := by simp [norm_exp,mul_re]
  rw [pulse,norm_mul,norm_mul,pw,ee,mul_one]
  apply (mul_le_mul_of_nonneg_left (U t ht).1 (by positivity : 0 ≤ t*Real.sqrt t)).trans
  rw [show t*Real.sqrt t * (K * Real.sqrt t) = K*t^2 by
        rw [mul_mul_mul_comm, ← sq,Real.sq_sqrt ht.le];ring,Initial.growth]
  apply mul_le_mul_of_nonneg_left _ hK
  rcases le_total t 1 with h|h
  · linarith [pow_le_one₀ ht.le h (n := 2),show 0 ≤ t^3 by positivity]
  linarith [show t^2 ≤ t^3 by exact pow_le_pow_right₀ h (by norm_num)]

lemma packet_zero (h : Modulation f) (hf : FastFamily r r (fun _ t => f t 0))
    (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) :
    Tendsto (fun e => ∫ T in Ioi (1:ℝ),
      weightAt e T * (pulse m r s u T * f T 0)) (𝓝[>] 0) (𝓝 0) := by
  let g := fun d T => demod r d u du T * f T 0
  obtain ⟨K,k,F⟩ := (FastFamily.of_bound (demod_bound bd)
    (demod_rate hu bd hr ((neg_sq s).trans hs)) (demod_regular hu hr ((neg_sq s).trans hs))).mul hf
  have W : Fast K (g (-s)) := F r ⟨le_rfl,le_rfl⟩
  obtain ⟨L,l,G⟩ := (SlowFamily.of_bound (reverse_decay hu bd hr hs)
    (demod_regular hu hr hs).continuousOn).mul_fast hf
  have Y : Slow L (g s) := G r ⟨le_rfl,le_rfl⟩
  have ig : ContinuousOn (g s) (Ioi 0) :=
    (demod_regular hu hr hs).continuousOn.mul (h.continuous 0 le_rfl)
  obtain ⟨A,hA⟩ := slow_bound m l
  obtain ⟨B',hB⟩ := fast_bound m hr k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have b : Tendsto (fun e : ℝ => (A+B')*Real.sqrt e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (A+B')
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with e he v
  have a (T : ℝ) : weightAt e T * (pulse m r s u T * f T 0) =
      Initial.tail m e (freqAt r s s r) (g s) T + Initial.tail m e (freqAt r s (-s) r) (g (-s)) T := by
    rw [← mul_assoc,resolve_pulse m e T u du]
    simp only [Initial.tail,g,add_mul,mul_assoc]
  simp_rw [a]
  rw [integral_add (Y.integrable m _ he (ig.mono (Ici_subset_Ioi.mpr one_pos))) (W.integrable m _ he),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA e _ _ he (le_of_lt v) Y)
    (hB e _ _ he (le_of_lt v) (freq_bound hr hs le_rfl) W))

def packet (m r s : ℝ) (u : Wave) (f : ℝ → Wave) (w : Cutoffs) :=
  pulse m r s u (-w.a) * f (-w.a) w.b

theorem read_packet (h : Modulation f) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hf : FastFamily r r (fun _ t => f t 0))
    (hr : 0 < r) (hs : s^2=1) (hm : m ≠ 0) :
    Reads (packet m r s u f) 0 := by
  let F := fun (_ : ℝ) T b => pulse m r s u T * f T b
  have cont (x b : ℝ) (hb : b ≤ 0) : ContinuousOn (fun t => F x t b) (Ioi 0) :=
    (pulse_cont r s hu).mul (h.continuous b hb)
  have eq (t a : ℝ) (ha : 0 < a) (ht : 0 < t) :
      sampleAt (packet m r s u f) a t = F r t (-a) := by
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩]
    simp only [packet,neg_neg,F]
  have Y : SurfaceBounds {r} F := by
    obtain ⟨K,k,uK⟩ := pulse_bound hu bd hm
    obtain ⟨M,j,B⟩ := h.uniform
    refine ⟨cont,⟨K*M,mul_nonneg k j,?_⟩,?_⟩
    · intro _ _ t b ht hb
      apply (norm_mul_le _ _).trans
      have e := mul_le_mul (uK t ht) (B t b ht hb)
        (norm_nonneg _) (show 0 ≤ Initial.growth K t by unfold Initial.growth; positivity)
      exact e.trans_eq (by unfold Initial.growth;ring)
    · intro t ht
      have l : Tendsto (fun z : ℝ × ℝ => -z.1)
          ((𝓝[>] 0) ×ˢ 𝓟 ({r} : Set ℝ)) future := by
        have g : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 ({r} : Set ℝ)) (𝓝[>] 0) := tendsto_fst
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa using (g.mono_right nhdsWithin_le_nhds).neg
        filter_upwards [g.eventually self_mem_nhdsWithin] with z hz
        exact neg_lt_zero.mpr hz
      have a := (((h.limit t ht).comp l).const_mul (pulse m r s u t)).const_sub
        (pulse m r s u t * f t 0)
      rw [sub_self] at a
      exact a
  constructor
  · intro e a _ ha h1
    have c := (cont r (-a) (neg_nonpos.mpr ha.le)).mono
      (show uIcc a a⁻¹ ⊆ Ioi 0 from fun _ ht => Clock.InIn.pos ha h1 ht)
    have d : EqOn (sampleAt (packet m r s u f) a) (fun t => F r t (-a)) (uIcc a a⁻¹) :=
      fun t ht => eq t a ha (Clock.InIn.pos ha h1 ht)
    exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul
      (c.congr d)).intervalIntegrable
  obtain ⟨J,j,v⟩ := Y.means
  refine ⟨fun e => J e r,?_,?_⟩
  · intro e he
    apply ((j e he).tendsto_at (mem_singleton r)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha h1
    exact (average_ext e a ha h1 (fun t ht => eq t a ha ht)).symm
  · have z := (v.tendsto_at (mem_singleton r)).add (packet_zero h hf hu bd hr hs)
    simpa only [F,sub_add_cancel,add_zero] using z
end MWZ.Fields

