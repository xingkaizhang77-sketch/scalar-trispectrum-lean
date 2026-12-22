module
public import Clock.SoftRetarded
public import Clock.Vacuum
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-! Removing both cutoffs from the nonderivative soft insertion (B.1).
The past integral is absolutely convergent. At the future end the
finite part is the bracket subtraction fixed by the mode equation. -/
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn

variable {k m s : ℝ} {u du v dv F G D : Wave}

/-- Absolute integrability at the past end follows from the vacuum
asymptotics and the elementary light wave. -/
theorem past_integrable {a : ℝ} (ha : a < 0) (hv : Free k (Δ m) v dv)
    (p : pastBound (fun t : ℝ => v t/t))
    (hf : Reg F) (q : pastBound (fun t : ℝ => F t/t)) :
    IntegrableOn (fun t : ℝ => density v F (-t)) (Ioi (-a)) := by
  have hc : ContinuousOn (fun t : ℝ => density v F (-t)) (Ici (-a)) :=
    (density_cont hv hf).comp continuous_neg.continuousOn fun t ht =>
      neg_lt_zero.mpr ((neg_pos.mpr ha).trans_le ht)
  have h : (fun t : ℝ => density v F (-t)) =O[atTop] (fun t : ℝ => t^(-2:ℝ)) := by
    have r := (p.mul q).comp_tendsto (tendsto_neg_atTop_atBot (G := ℝ))
    have w := r.mul (isBigO_refl (fun t : ℝ => ((t:ℂ)^2)⁻¹) atTop).norm_right
    apply w.congr'
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' := ofReal_ne_zero.mpr ht.ne'
      simp only [Function.comp_apply,density,ofReal_neg]
      field_simp
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp [Real.rpow_neg ht.le]
  have i : IntegrableAtFilter (fun t : ℝ => t^(-2:ℝ)) atTop volume :=
    ⟨Ioi 1,Ioi_mem_atTop 1,integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩
  exact (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (hc.locallyIntegrableOn measurableSet_Ici) h i).mono_set
    Ioi_subset_Ici_self

abbrev bareSource (l k : ℝ) (s : ℂ) (hs : s^2=1) :=
  source (-l) I 0 (external k s hs)

lemma early (l k s : ℝ) (hs : (s:ℂ)^2=1) :
    pastBound (fun t : ℝ => bareSource l k s hs t/t) := by
  have p : pastBound (power (ix (-l))) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_lt_atBot 0] with x hx
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
    simp [ix]
  have w := p.mul ((light_incoming k s (extNorm k) hs).1.const_mul_left I)
  simp only [mul_one] at w
  apply w.congr_left
  intro t
  simp [bareSource,source,external,mul_div_assoc]

def past (a : ℝ) (v F : Wave) := ∫ t in Ioi (-a), density v F (-t)

lemma incoming_integral {a : ℝ} (ha : a < 0) (hv : Free k (Δ m) v dv)
    (p : pastBound (fun t : ℝ => v t/t)) (hf : Reg F) (q : pastBound (fun t : ℝ => F t/t)) :
    Tendsto (fun t => ∫ x in t..a, density v F x) atBot (𝓝 (past a v F)) := by
  have h := intervalIntegral_tendsto_integral_Ioi _ (past_integrable ha hv p hf q)
    (tendsto_neg_atBot_atTop (G := ℝ))
  simpa only [past,intervalIntegral.integral_comp_neg,neg_neg] using h


variable (L : Kernel k (Δ m)) (P : Sol k (Δ m) D)

/-- The split at η = −1 is arbitrary. All the terms in this formula are
separately convergent. -/
def wightman (F G : Wave) : Wave := fun x =>
  L.u x * (past (-1) L.v F + coeff P (-1) 0 L.v L.dv F) -
  L.v x * (past (-1) L.u G + coeff P (-1) 0 L.u L.du G)

def wightmanAt (F G : Wave) (a b x : ℝ) :=
  L.u x * (∫ t in a..b, density L.v F t) - L.v x * (∫ t in a..b, density L.u G t)

def endpoint (b x : ℝ) :=
  L.u x * bracket P L.v L.dv b - L.v x * bracket P L.u L.du b

variable {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
  (ha : Tendsto (fun i => (C i).a) f atBot)
  (hb : Tendsto (fun i => (C i).b) f future)

include ha hb in
theorem wightman_limit (hm : m ≠ 0)
    (hu : pastBound (fun t : ℝ => L.u t/t)) (hv : pastBound (fun t : ℝ => L.v t/t))
    (hf : Reg F) (hg : Reg G) (hF : quad (F-D)) (hG : quad (G-D))
    (p : pastBound (fun t : ℝ => F t/t)) (q : pastBound (fun t : ℝ => G t/t)) (x : ℝ) :
    Tendsto (fun i => wightmanAt L F G (C i).a (C i).b x - endpoint L P (C i).b x)
      f (𝓝 (wightman L P F G x)) := by
  have h : (-1:ℝ) < 0 := by norm_num
  have r := (((incoming_integral h L.hv hv hf p).comp ha).add
    ((coeff_limit P hm L.hv hf hF h).comp hb)).const_mul (L.u x)
  have t := (((incoming_integral h L.hu hu hg q).comp ha).add
    ((coeff_limit P hm L.hu hg hG h).comp hb)).const_mul (L.v x)
  apply (r.sub t).congr'
  apply Eventually.of_forall
  intro i
  have j := density_cont L.hv hf
  have l := density_cont L.hu hg
  simp only [Function.comp_apply,wightmanAt,endpoint]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((j.mono (negInterval (C i).ha h)).intervalIntegrable)
    ((j.mono (negInterval h (C i).hb)).intervalIntegrable),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((l.mono (negInterval (C i).ha h)).intervalIntegrable)
    ((l.mono (negInterval h (C i).hb)).intervalIntegrable)]
  ring

/-- The contribution of the interval between the open time and the
future endpoint is the same Green difference on each branch. -/
def retarded (F : Wave) (b x : ℝ) :=
  L.v x * (∫ t in x..b, density L.u F t) - L.u x * (∫ t in x..b, density L.v F t)

lemma retarded_limit (hm : m ≠ 0) (hf : Reg F) (hF : quad (F-D)) (x : ℝ) (hx : x < 0) :
    Tendsto (fun b => retarded L F b x + endpoint L P b x)
      future (𝓝 (P.f x + tail L (F-D) x)) := by
  have e := ((coeff_limit P hm L.hu hf hF hx).const_mul (L.v x)).sub
    ((coeff_limit P hm L.hv hf hF hx).const_mul (L.u x))
  have n := ofReal_ne_zero.mpr hx.ne
  have r : L.u x*bracket P L.v L.dv x - L.v x*bracket P L.u L.du x = P.f x := by
    unfold bracket
    field_simp
    linear_combination P.f x*L.wr x hx
  have b : P.f x + tail L (F-D) x =
      L.v x * coeff P x 0 L.u L.du F - L.u x * coeff P x 0 L.v L.dv F := by
    rw [← r]
    unfold coeff tail
    ring
  rw [b]
  apply e.congr'
  apply Eventually.of_forall
  intro t
  unfold retarded endpoint
  ring

theorem factorize (hf : Reg F) (hg : Reg G)
    (c : Cutoffs) (x : ℝ) (hx : x < 0) :
    plus L c.a c.b F G x = wightmanAt L F G c.a c.b x + retarded L F c.b x ∧
    minus L c.a c.b F G x = wightmanAt L F G c.a c.b x + retarded L G c.b x := by
  have j := density_cont L.hv hf
  have l := density_cont L.hu hg
  unfold plus minus wightmanAt retarded
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((j.mono (negInterval c.ha hx)).intervalIntegrable)
    ((j.mono (negInterval hx c.hb)).intervalIntegrable),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((l.mono (negInterval c.ha hx)).intervalIntegrable)
    ((l.mono (negInterval hx c.hb)).intervalIntegrable)]
  constructor <;> ring


variable (H : Vacuum k m) (l : ℝ)

abbrev Fplus := bareSource l k (-1) (by norm_num)
abbrev Fminus := bareSource l k 1 (by norm_num)
abbrev vacuumPart := particular k (-l) m I (extNorm k)
abbrev W := wightman H.kernel (vacuumPart (k := k) (m := m) l)
  (Fplus (k := k) l) (Fminus (k := k) l)

/-- Equation (B.1) with the overall α/Λ stripped. -/
def B1 (c : Cutoffs) (x : ℝ) :=
  ∫ t in c.a..c.b, power (ix (-l)) t / (t:ℂ)^4 *
    (conj (H.u x)*H.u t*(external k 1 (by norm_num)).f t -
      H.u x*conj (H.u t)*(external k (-1) (by norm_num)).f t)

lemma rgP : Reg (Fplus (k := k) l) := source_reg _ _ _ _
lemma rgM : Reg (Fminus (k := k) l) := source_reg _ _ _ _
lemma qP : quad (Fplus (k := k) l - forcing k (-l) m I (extNorm k)) :=
  residual_quad (U := external k (-1) (by norm_num))
    (light_jet k (-1) (extNorm k) (by norm_num)) k (-l) m I 0
lemma qM : quad (Fminus (k := k) l - forcing k (-l) m I (extNorm k)) :=
  residual_quad (U := external k 1 (by norm_num))
    (light_jet k 1 (extNorm k) (by norm_num)) k (-l) m I 0

theorem B1_eq (c : Cutoffs) (x : ℝ) :
    B1 H l c x = wightmanAt H.kernel (Fplus (k := k) l) (Fminus (k := k) l) c.a c.b x := by
  have j := (density_cont H.kernel.hv (rgP (k := k) l)).mono (negInterval c.ha c.hb)
  have t := (density_cont H.kernel.hu (rgM (k := k) l)).mono (negInterval c.ha c.hb)
  unfold B1 wightmanAt
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (j.intervalIntegrable.const_mul _)
      (t.intervalIntegrable.const_mul _)]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Vacuum.kernel,Vacuum.v,density,Fplus,Fminus,bareSource,source,zero_mul,add_zero]
  ring_nf
  simp only [I_sq]
  ring

include ha hb in
theorem B1_limit (hm : m ≠ 0) (x : ℝ) :
    Tendsto (fun i => B1 H l (C i) x - endpoint H.kernel (vacuumPart l) (C i).b x)
      f (𝓝 (W H l x)) := by
  have p : pastBound (fun t : ℝ => Fplus (k := k) l t / t) := by
    simpa only [ofReal_neg,ofReal_one] using early l k (-1) (by norm_num)
  have q : pastBound (fun t : ℝ => Fminus (k := k) l t / t) := by
    simpa only [ofReal_one] using early l k 1 (by norm_num)
  simp only [B1_eq]
  exact wightman_limit H.kernel (vacuumPart l) C ha hb hm H.posData.incoming.1
    H.negData.incoming.1 (rgP (k := k) l) (rgM (k := k) l) (qP (k := k) (m := m) l) (qM (k := k) (m := m) l) p q x

def plusLine (c : Cutoffs) (x : ℝ) :=
  let w := c.window (-l) m
  (w.solve (forward w H.kernel (Fminus (k := k) l)) _ (rgP (k := k) l)).f x
def minusLine (c : Cutoffs) (x : ℝ) :=
  let w := c.window (-l) m
  (w.solve (backward w H.kernel (Fplus (k := k) l)) _ (rgM (k := k) l)).f x

def pastTail (k l m : ℝ) (H : Vacuum k m) (s : ℂ) (hs : s^2 = 1) :=
  tail H.kernel (bareSource l k s hs - forcing k (-l) m I (extNorm k))

include ha hb in
/-- From the two complete SK lines to (B.1). The two cutoffs may approach
their endpoints jointly. After multiplication by the hard interaction phase,
the order-one particular solution is a constant and both residuals
are O(η²). The same finite Wightman pair carries the order-3/2 term. -/
theorem vacuum_mixing (hm : m ≠ 0) :
    ∃ R S : Wave, quad R ∧ quad S ∧
      R = pastTail k l m H (-1) (by norm_num) ∧ S = pastTail k l m H 1 (by norm_num) ∧
      ∀ x : ℝ, x < 0 →
        Tendsto (fun i => plusLine H l (C i) x) f
          (𝓝 (W H l x + (localTerm (-l) m I (extNorm k) x + R x))) ∧
        Tendsto (fun i => minusLine H l (C i) x) f
          (𝓝 (W H l x + (localTerm (-l) m I (extNorm k) x + S x))) := by
  refine ⟨_,_,tail_small H.kernel hm (qP (k := k) (m := m) l),tail_small H.kernel hm (qM (k := k) (m := m) l),rfl,rfl,?_⟩
  intro x hx
  have e := B1_limit C ha hb H l hm x
  have t := retarded_limit H.kernel (vacuumPart l) hm (rgP (k := k) l) (qP (k := k) (m := m) l) x hx
  have v := retarded_limit H.kernel (vacuumPart l) hm (rgM (k := k) l) (qM (k := k) (m := m) l) x hx
  have a (c : Cutoffs) := from_ordered H.kernel (c.window (-l) m) (rgP (k := k) l) (rgM (k := k) l)
  have b (c : Cutoffs) := factorize H.kernel (rgP (k := k) l) (rgM (k := k) l) c x hx
  constructor
  · apply (e.add (t.comp hb)).congr'
    apply Eventually.of_forall
    intro i
    simp only [Function.comp_apply,plusLine,(a (C i)).1,B1_eq]
    simp only [Cutoffs.window,(b (C i)).1]
    ring
  · apply (e.add (v.comp hb)).congr'
    apply Eventually.of_forall
    intro i
    simp only [Function.comp_apply,minusLine,(a (C i)).2,B1_eq]
    simp only [Cutoffs.window,(b (C i)).2]
    ring

end Clock.Bulk.SoftRetarded
