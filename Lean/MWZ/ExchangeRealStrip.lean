module
public import MWZ.ExchangeRealTail
/-! A comparison on nested real time windows with the same lower endpoint,
both before and after sending that endpoint to the infinite past. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Tilt
variable {n : ℕ} {F : Times n → ℂ} {A B : ℝ} {G H : Cutoffs → ℂ}

def early (G : Cutoffs → ℂ) (x : ℝ) := limUnder atBot (fun a => sampled G (a,-x))

structure Controlled (A : ℝ) (G : Cutoffs → ℂ) : Prop where
  finite : ∀ x y : ℝ, 0<y → y≤x → x≤1 → ∀ a : ℝ,
    ‖sampled G (a,-x) - sampled G (a,-y)‖ ≤ A*x^((1:ℝ)/8)
  hasPast : ∀ x : ℝ, 0<x → ∃ z, Tendsto (fun a => sampled G (a,-x)) atBot (𝓝 z)

lemma Controlled.past (g : Controlled A G) (x : ℝ) (hx : 0<x) :
    Tendsto (fun a => sampled G (a,-x)) atBot (𝓝 (early G x)) := by
  obtain ⟨_,v⟩ := g.hasPast x hx
  rw [early,v.limUnder_eq]
  exact v

lemma Controlled.limit (g : Controlled A G) (x y : ℝ) (hy : 0<y) (hyx : y≤x) (hx : x≤1) :
    ‖early G x - early G y‖ ≤ A*x^((1:ℝ)/8) :=
  le_of_tendsto (((g.past x (hy.trans_le hyx)).sub (g.past y hy)).norm)
    (.of_forall (g.finite x y hy hyx hx))

lemma sample_add (u : ℝ × ℝ) :
    sampled (fun w => G w + H w) u = sampled G u + sampled H u := by
  unfold sampled
  split <;> simp

lemma Controlled.add (g : Controlled A G) (h : Controlled B H) :
    Controlled (A+B) (fun w => G w + H w) := by
  constructor
  · intro x y hy hyx hx a
    rw [sample_add,sample_add,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (g.finite x y hy hyx hx a) (h.finite x y hy hyx hx a))
  · intro x hx
    exact ⟨_,((g.past x hx).add (h.past x hx)).congr'
      (.of_forall fun _ => (sample_add _).symm)⟩

lemma Controlled.mono (g : Controlled A G) (h : A ≤ B) : Controlled B G := by
  refine ⟨?_,g.hasPast⟩
  intro x y hy hyx hx a
  exact (g.finite x y hy hyx hx a).trans (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (hy.trans_le hyx).le _))

lemma exists_past (g : ∀ w, G w = ∫ z, F z ∂base (window w) n)
    (h : Integrable F (base allTime n)) (x : ℝ) (hx : 0<x) :
    ∃ z, Tendsto (fun a => sampled G (a,-x)) atBot (𝓝 z) := by
  let S := univ.pi (fun _ : Fin n => Iic (-x))
  have m (a : ℝ) : MeasurableSet (@cutAt n (a,-x)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have t : Tendsto (fun a => ∫ z, (cutAt (a,-x)).indicator F z ∂base allTime n)
      atBot (𝓝 (∫ z, S.indicator F z ∂base allTime n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h.norm ?_
    · exact .of_forall fun a => h.aestronglyMeasurable.indicator (m a)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · refine .of_forall fun z => tendsto_const_nhds.congr' ?_
      have l : ∀ᶠ a in atBot, ∀ i, a ≤ z i := eventually_all.mpr fun i => eventually_le_atBot _
      filter_upwards [l] with a ha
      have e : z ∈ cutAt (a,-x) ↔ z ∈ S := by
        simp only [cutAt,S,Set.mem_pi,mem_univ,true_implies,mem_Icc,mem_Iic,ha,true_and]
      by_cases k : z ∈ S
      · rw [indicator_of_mem k,indicator_of_mem (e.mpr k)]
      · rw [indicator_of_notMem k,indicator_of_notMem (mt e.mp k)]
  refine ⟨_,t.congr' ?_⟩
  filter_upwards [eventually_lt_atBot (0:ℝ)] with a ha
  let w : Cutoffs := ⟨a,-x,ha,neg_lt_zero.mpr hx⟩
  rw [sampled,dite_eq_left (show (a,-x).1 < 0 ∧ (a,-x).2 < 0 from ⟨ha,w.hb⟩),g,
    integral_indicator (m a)]
  exact congrArg (fun μ => ∫ z, F z ∂μ) (Tilt.cut_eq w)

def size (n : ℕ) := ∫ z, ‖envelope z‖ ∂base allTime n
lemma size_pos (n : ℕ) : 0 ≤ size n := integral_nonneg fun _ => norm_nonneg _

lemma difference {x y a : ℝ} (hy : 0<y) (hyx : y≤x) (hx : x≤1)
    (c : 0≤A) (h : ∀ᵐ z ∂base allTime n, ‖F z‖ ≤ A * ‖env z‖) :
    ∀ᵐ z ∂base allTime n,
      ‖(cutAt (a,-x)).indicator F z - (cutAt (a,-y)).indicator F z‖ ≤
        A*x^((1:ℝ)/8)*‖envelope z‖ := by
  have xp := hy.trans_le hyx
  filter_upwards [Tilt.support n,h] with z hz hF
  have nn : 0 ≤ A*x^((1:ℝ)/8)*‖envelope z‖ := by positivity
  by_cases hs : z ∈ cutAt (a,-x)
  · have hu : z ∈ cutAt (a,-y) := by
      intro i hi
      exact ⟨(hs i hi).1,le_trans (hs i hi).2 (neg_le_neg hyx)⟩
    rwa [indicator_of_mem hs,indicator_of_mem hu,sub_self,norm_zero]
  rw [indicator_of_notMem hs]
  by_cases hu : z ∈ cutAt (a,-y)
  · rw [indicator_of_mem hu,zero_sub,norm_neg,mul_assoc]
    have i : ∃ i, -x < z i := by
      by_contra! h'
      exact hs fun i hi => ⟨(hu i hi).1,h' i⟩
    obtain ⟨i,hi⟩ := i
    exact hF.trans (mul_le_mul_of_nonneg_left (strip hz i hi hx) c)
  · rwa [indicator_of_notMem hu,sub_self,norm_zero]

lemma joint (g : ∀ w, G w = ∫ z, F z ∂base (window w) n)
    (h : Integrable F (base allTime n)) (c : 0≤A)
    (b : ∀ᵐ z ∂base allTime n, ‖F z‖ ≤ A * ‖env z‖) : Controlled (A*size n) G := by
  refine ⟨?_,exists_past g h⟩
  intro x y hy hyx hx a
  have xp := hy.trans_le hyx
  have u := size_pos n
  by_cases ha : a<0
  · have m (x : ℝ) : MeasurableSet (@cutAt n (a,-x)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have eq (t : ℝ) (ht : 0<t) :
        sampled G (a,-t) = ∫ z, (cutAt (a,-t)).indicator F z ∂base allTime n := by
      let w : Cutoffs := ⟨a,-t,ha,neg_lt_zero.mpr ht⟩
      rw [sampled,dite_eq_left (show (a,-t).1 < 0 ∧ (a,-t).2 < 0 from ⟨ha,w.hb⟩),g,
        integral_indicator (m t)]
      exact congrArg (fun μ => ∫ z, F z ∂μ) (Tilt.cut_eq w).symm
    rw [eq x xp,eq y hy,← integral_sub (h.indicator (m x)) (h.indicator (m y))]
    apply (norm_integral_le_of_norm_le (envelope_int.norm.const_mul _)
      (difference hy hyx hx c b)).trans
    rw [integral_const_mul]
    unfold size
    exact le_of_eq (by ring)
  · simp only [sampled,ha,false_and,↓reduceDIte,sub_self,norm_zero]
    positivity

end MWZ.ExchangeReal
