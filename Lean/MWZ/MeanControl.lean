module
public import MWZ.TraceResult
/-! Passage from a past limit to the particular Abel mean used on the two
time windows. The initial cutoff can approach the turning surface, so a
bound at zero is also needed. -/
open Complex Set Filter MeasureTheory Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean

def major (T : ℝ) := T ^ (-(3/2:ℝ))
structure Safe (F : Wave) : Prop where
  cont : Bulk.Reg F
  near : F =O[future] fun x => major (-x)

variable {F G : Wave} {x : ℂ}
lemma Safe.add (u : Safe F) (v : Safe G) : Safe (fun x => F x + G x) :=
  ⟨u.cont.add v.cont,u.near.add v.near⟩
lemma Safe.sub (u : Safe F) (v : Safe G) : Safe (fun x => F x - G x) :=
  ⟨u.cont.sub v.cont,u.near.sub v.near⟩
lemma Safe.scale (u : Safe F) (c : ℂ) : Safe (fun x => c * F x) :=
  ⟨u.cont.const_mul c,u.near.const_mul_left c⟩
lemma stable (hc : Bulk.Reg F) (hb : bounded F) : Safe F := by
  refine ⟨hc,hb.trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with t ht
  have z := neg_pos.mpr ht.2
  simp only [one_mul,norm_one,Real.norm_eq_abs]
  exact le_trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos z
    (by linarith [ht.1]) (by norm_num : -(3/2:ℝ) ≤ 0)) (le_abs_self _)

lemma envelope (u : Safe F) (h : Tendsto F atBot (𝓝 x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ‖F (-T)‖ ≤ C*(1+major T) := by
  obtain ⟨K,pk,hk⟩ := u.near.exists_pos
  obtain ⟨b,bn,g⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hk.bound
  obtain ⟨a,ha⟩ := eventually_atBot.1 (h.norm.eventually (gt_mem_nhds
    (show ‖x‖ < ‖x‖+1 by linarith)))
  obtain ⟨D,m⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (u.cont.mono (show Icc a b ⊆ Iio 0 from fun _ hz => hz.2.trans_lt bn))
  let C := max K (max D (‖x‖+1))
  have e : K ≤ C := le_max_left _ _
  have l : 0 ≤ C := pk.le.trans e
  refine ⟨C,l,fun T ht => ?_⟩
  have q : 0 ≤ major T := Real.rpow_nonneg ht.le _
  have r : C ≤ C*(1+major T) := by nlinarith
  by_cases y : b < -T
  · have j := g (show -T ∈ Ioo b 0 from ⟨y,neg_lt_zero.mpr ht⟩)
    change ‖F (-T)‖ ≤ K * ‖major (- -T)‖ at j
    simp only [neg_neg,Real.norm_of_nonneg q] at j
    exact j.trans (by nlinarith)
  by_cases z : -T ≤ a
  · exact le_trans (le_trans (le_of_lt (ha _ z))
      ((le_max_right _ _).trans (le_max_right _ _))) r
  · exact (m _ ⟨(not_le.mp z).le,not_lt.mp y⟩).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans r)

def bound (C e T : ℝ) := C * (T*Real.exp (-e*T)+T^(-(1/2:ℝ))*Real.exp (-e*T))
lemma integrable (C : ℝ) {e : ℝ} (he : 0 < e) : IntegrableOn (bound C e) (Ioi 0) := by
  have v (r : ℝ) (h : -1 < r) :
      IntegrableOn (fun x : ℝ => x^r * Real.exp (-e*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow h one_pos he
  have u : IntegrableOn (fun x : ℝ => x*Real.exp (-e*x)) (Ioi 0) := by
    simpa using v 1 (by norm_num)
  exact (u.add (v _ (by norm_num))).const_mul _

lemma basic {C T : ℝ} (hT : 0 < T) (e : ℝ) {Y : ℂ} (h : ‖Y‖ ≤ C * (1+major T)) :
    ‖weightAt e T * Y‖ ≤ bound (e^2*C) e T := by
  rw [weightAt,norm_mul,norm_mul,norm_mul,norm_exp,norm_pow,norm_real,norm_real,
    Real.norm_of_nonneg hT.le,Real.norm_eq_abs,sq_abs,mul_re,neg_re,ofReal_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  have r : T * major T = T^(-(1/2:ℝ)) := by
    have f := Real.rpow_add hT 1 (-(3/2:ℝ))
    rw [Real.rpow_one,show 1 + -(3/2:ℝ) = -(1/2:ℝ) by norm_num] at f
    exact f.symm
  unfold bound
  rw [← r]
  ring
end MWZ.Mean
