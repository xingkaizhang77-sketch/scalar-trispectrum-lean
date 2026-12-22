module
public import Clock.ContactAverage
public import Clock.HardTailDamping
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Construct the common linear reading from regulated integrals.
The extension is used only to apply linear identities on the test space.
For every convergent test the value is fixed by the regulator limits. -/
open Complex MeasureTheory Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

def Regular (F : Cutoffs → ℂ) : Prop :=
  ∀ e a : ℝ, 0 < e → 0 < a → a < 1 →
    IntervalIntegrable (fun x => weightAt e x * sampleAt F a x) volume a a⁻¹

def Reads (F : Cutoffs → ℂ) (x : ℂ) : Prop :=
  Regular F ∧ Evaluates (observation F) x

variable {F G : Cutoffs → ℂ} {x y : ℂ}

lemma Reads.unique (h : Reads F x) (k : Reads F y) : x = y := by
  obtain ⟨_,A,ha,ea⟩ := h
  obtain ⟨_,B,hb,eb⟩ := k
  apply tendsto_nhds_unique ea
  apply eb.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact tendsto_nhds_unique (hb e he) (ha e he)

lemma Reads.zero : Reads (fun _ => 0) 0 := by
  have z : ∀ a, sampleAt (fun _ => (0:ℂ)) a = fun _ => 0 := by
    intro a;ext t : 1; unfold sampleAt; split <;> rfl
  constructor
  · intro e a _ _ _; simp [z]
  · refine ⟨fun _ => 0,?_,tendsto_const_nhds⟩
    intro e _
    apply tendsto_const_nhds.congr
    intro a
    simp [observation,InIn.average,z]

lemma Reads.add (h : Reads F x) (k : Reads G y) : Reads (F+G) (x+y) := by
  have v (a t : ℝ) : sampleAt (F+G) a t = sampleAt F a t + sampleAt G a t := by
    unfold sampleAt; split <;> simp
  constructor
  · intro e a he ha hs
    simp only [v,mul_add]
    exact (h.1 e a he ha hs).add (k.1 e a he ha hs)
  obtain ⟨A,hA,tA⟩ := h.2
  obtain ⟨B,hB,tB⟩ := k.2
  refine ⟨_,fun e he => ((hA e he).add (hB e he)).congr' ?_,tA.add tB⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  simp only [observation,InIn.average,v,mul_add]
  rw [intervalIntegral.integral_add (h.1 e a he ha hs) (k.1 e a he ha hs)]
  ring

lemma Reads.scale (h : Reads F x) (d : ℂ) : Reads (d • F) (d*x) := by
  have v (a t : ℝ) : sampleAt (d • F) a t = d*sampleAt F a t := by
    unfold sampleAt; split <;> simp
  constructor
  · intro e a he ha hs
    simp only [v,mul_left_comm (weightAt e _) d]
    exact (h.1 e a he ha hs).const_mul d
  apply (h.2.scale d).congr
  intro e a _ _
  simp only [observation,InIn.average,v,mul_left_comm (weightAt e _) d,intervalIntegral.integral_const_mul]
  ring

def tests : Submodule ℂ (Cutoffs → ℂ) where
  carrier := {F | ∃ v, Reads F v}
  add_mem' := by
    rintro _ _ ⟨x,h⟩ ⟨y,k⟩
    exact ⟨_,h.add k⟩
  zero_mem' := ⟨_,Reads.zero⟩
  smul_mem' := by
    rintro c _ ⟨x,h⟩
    exact ⟨_,h.scale c⟩

private def readTest : tests →ₗ[ℂ] ℂ where
  toFun f := Classical.choose (show ∃ v, Reads f.val v from f.property)
  map_add' f g := by
    have h (u : tests) := Classical.choose_spec (show ∃ v, Reads u.val v from u.property)
    exact (h (f+g)).unique ((h f).add (h g))
  map_smul' d f := by
    have h (u : tests) := Classical.choose_spec (show ∃ v, Reads u.val v from u.property)
    exact (h (d • f)).unique ((h f).scale d)

/-- Existence follows from linearity on the subspace of convergent
integrals. The values of the extension elsewhere have no physical use. -/
theorem reading_exists : ∃ T : (Cutoffs → ℂ) →ₗ[ℂ] ℂ,
    ∀ F v, Reads F v → T F = v := by
  obtain ⟨T,eq⟩ := readTest.exists_extend
  refine ⟨T,?_⟩
  intro f v h
  let g : tests := ⟨f,v,h⟩
  exact (LinearMap.congr_fun eq g).trans
    ((Classical.choose_spec (show ∃ v, Reads g.val v from g.property)).unique h)

variable {r m : ℝ} (l p q : ℝ) (L : Kernel r (Δ m))

def functional (T : (Cutoffs → ℂ) →ₗ[ℂ] ℂ) : Extract (Δ m) (ix l) p q r :=
  T.comp ({ toFun := fun f c => extract l p q L c f
            map_add' := fun _ _ => by ext c : 1; simp
            map_smul' := fun _ _ => by ext c : 1; simp } : (Sample (Δ m) (ix l) p q r → ℂ) →ₗ[ℂ] (Cutoffs → ℂ))


private lemma primitive_regular (F : Cutoffs → ℂ) (g : Wave)
    (h : ∀ c, F c = ∫ x in -c.b..-c.a, g x) (hg : ContinuousOn g (Ioi 0)) :
    Regular F := by
  intro e a _ ha hs
  have c : ContinuousOn (sampleAt F a) (uIcc a a⁻¹) := by
    have e1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((hg.mono (fun _ hx => pos ha hs hx : uIcc a a⁻¹ ⊆ Ioi 0)).integrableOn_uIcc)
    apply e1.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩,h]
    simp only [neg_neg]
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable

lemma read_Q (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Reads (fun c => extract l p q L c Sample.Q) (Q (l+m) r p q) := by
  refine ⟨primitive_regular _ _ ?_ (contact_cont (l+m) r p q), normalization l p q L hp hp' hq hr⟩
  intro c
  have i (j : ℂ) : IntervalIntegrable (InIn.vertex (l+m) (three r p q) j) volume (-c.b) (-c.a) :=
    (((Mcont _ _).mono (fun _ hx => (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)).trans_le hx.1 :
      uIcc (-c.b) (-c.a) ⊆ Ioi 0)).mul
      (show Continuous (fun x : ℝ => three (r:ℂ) p q (j*x)) by unfold three;fun_prop).continuousOn).intervalIntegrable
  rw [direct_eq l p q L c hp hp' hq hr]
  simp only [fp,add_sub_add_right_eq_sub,contactKernel,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (i _) (i _)]

def pairSource (w : ℝ) (p q r : ℂ) : Wave := fun x =>
  (sourceKernel w r 2 (-I) x - sourceKernel w r 2 I x)/(r*p*q)

theorem read_source (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Reads (fun c => extract l p q L c (fun A => A.forcing 2)) (sourceValue (l+m) p q r 2) := by
  have cc (j : ℂ) : ContinuousOn (sourceKernel (l+m) r 2 j) (Ioi 0) :=
    (Mcont _ _).mul (show Continuous (fun x : ℝ => (-I*j*x)^2*(1+r*j*x)) by fun_prop).continuousOn
  have pc : ContinuousOn (pairSource (l+m) p q r) (Ioi 0) :=
    ((cc _).sub (cc _)).div_const _
  have e (c : Cutoffs) : extract l p q L c (fun A => A.forcing 2) =
      ∫ x in -c.b..-c.a, pairSource (l+m) p q r x := by
    have i (j : ℂ) : IntervalIntegrable (sourceKernel (l+m) r 2 j) volume (-c.b) (-c.a) :=
      ((cc j).mono (fun _ hx => (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)).trans_le hx.1 :
        uIcc (-c.b) (-c.a) ⊆ Ioi 0)).intervalIntegrable
    rw [forcing_eq hp hp' hq hr l m L c 2]
    simp only [pairSource,sourceCut,tilt,ofReal_zero,zero_add,intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub (i _) (i _)]
  refine ⟨primitive_regular _ _ e pc, (forcing_damped (l+m) p q r).congr ?_⟩
  intro ε a ha hs
  symm
  trans InIn.average ε a (fun t => ∫ x in a..t, pairSource (l+m) p q r x)
  · apply average_ext ε a ha hs
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩,e]
    simp only [neg_neg]
  rw [average_integral _ _ _ ha hs pc]
  have i (j : ℂ) : IntervalIntegrable (fun x => damping ε x * sourceKernel (l+m) r 2 j x)
      volume a a⁻¹ := ((show Continuous (damping ε) by unfold damping;fun_prop).continuousOn.mul
        ((cc j).mono fun _ hx => pos ha hs hx)).intervalIntegrable
  simp only [pairSource,← mul_div_assoc,mul_sub,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (i _) (i _)]

end Clock.Bulk.SK
