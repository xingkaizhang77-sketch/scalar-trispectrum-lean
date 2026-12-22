module
public import MWZ.Signals
public import Clock.FiniteMatch

/-! The collapsed Wick trees in the late, two-power projection. At each end
there is one mode with two terms. The signed powers are expanded before
the two hard-vertex reductions. The projection removes the order-dependent
commutator at fixed integration variables before taking the limits. -/
open Complex Clock Clock.InIn QFT.InIn QFT.Wightman
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.FiniteCollapsed
open Modes

def index (m : ℝ) (s : Bool) : ℝ := if s then m else -m

def term (m : ℝ) (z : ℂ) (s : Bool) : Unit → ℂ :=
  fun _ => BD.late (index m s) * (if s then z else conj z)

/-- The lesser contraction reverses the endpoints. Its power labels flip
because the conjugation is now on the left. -/
def entry (m : ℝ) (z w : ℂ) (s t : Bool) : Pair :=
  ⟨modeSum (term m z s) (term m w t),modeSum (term m w (!t)) (term m z (!s))⟩

lemma complete (m : ℝ) (z w : ℂ) :
    let f := mode (BD.late m) (BD.late (-m))
    (∑ s : Bool, ∑ t : Bool, (entry m z w s t).greater) = modeSum (f z) (f w) ∧
    (∑ s : Bool, ∑ t : Bool, (entry m z w s t).lesser) = modeSum (f w) (f z) := by
  simp only [Fintype.sum_bool,entry,modeSum,Fintype.sum_unique,term,index,Modes.mode,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,map_add]
  constructor <;> ring

private lemma osc_mul (m : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    osc m (x*y) = osc m x * osc m y := by
  simp only [osc,Real.log_mul hx.ne' hy.ne',ix,← Complex.exp_add,ofReal_mul,ofReal_add]
  congr 1
  ring

/-- Check the expanded coefficients at physical times, including coincident
times. The powers of x and y on the left go into the two hard vertices.
The common real time factors of the late modes are stripped. -/
lemma physical {K L ks x y : ℝ} (m : ℝ) (hK : 0 < K) (hL : 0 < L)
    (hs : 0 < ks) (hx : 0 < x) (hy : 0 < y) :
    let D := entry m (osc m (ks/K)) (osc m (ks/L))
    let f := fun a => mode (BD.late m) (BD.late (-m)) (osc m (ks*a))
    let w := fun s t => osc (index m s) x * conj (osc (index m t) y)
    (∑ s : Bool, ∑ t : Bool, (D s t).greater * w s t) = modeSum (f (x/K)) (f (y/L)) ∧
    (∑ s : Bool, ∑ t : Bool, (D s t).lesser * w s t) = modeSum (f (y/L)) (f (x/K)) := by
  have neg (a : ℝ) : osc (-m) a = conj (osc m a) := by
    simp [osc,ix,← exp_conj]
  have h := complete m (osc m (ks*(x/K))) (osc m (ks*(y/L)))
  rw [show ks*(x/K)=ks/K*x by ring,show ks*(y/L)=ks/L*y by ring,
    osc_mul _ (div_pos hs hK) hx,osc_mul _ (div_pos hs hL) hy] at h
  dsimp only
  rw [show ks*(x/K)=ks/K*x by ring,show ks*(y/L)=ks/L*y by ring,
    osc_mul _ (div_pos hs hK) hx,osc_mul _ (div_pos hs hL) hy,← h.1,← h.2]
  simp only [Fintype.sum_bool,entry,modeSum,Fintype.sum_unique,term,index,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,neg,map_mul,
    starRingEnd_self_apply]
  constructor <;> ring

def branches (p q : End) (D : Pair) (X Y e x y : ℝ) :=
  reduced .collapsed X Y (fun a => p.k (phase a) e x)
    (fun b => conj (q.k (phase (!b)) e y)) D

/-- Compare the actual ordering with tied time labels at the same vertex
values. The subtracted difference contains only the commutator. -/
def ordered (p q : End) (D : Pair) (K L e x y : ℝ) :=
  branches p q D (-(x/K)) (-(y/L)) e x y - branches p q D (-(y/L)) (-(y/L)) e x y

def projected (p q : End) (D : Pair) (K L : ℝ) : Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹,
    branches p q D (-(x/K)) (-(y/L)) e x y - ordered p q D K L e x y) +
    (D.lesser*p.ct r - D.greater*p.ct r) *
      (conj (∫ y in r..r⁻¹, q.k I e y) - conj (∫ y in r..r⁻¹, q.k (-I) e y))

lemma branches_eq (p q : End) (D : Pair) (X Y e x y : ℝ) :
    branches p q D X Y e x y = Clock.InIn.sk D.lesser D.greater
      (p.k I e x) (p.k (-I) e x) (conj (q.k (-I) e y)) (conj (q.k I e y)) (Y < X) := by
  simp only [branches,reduce_tree,exchange_sk,QFT.InIn.phase,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false]

lemma ordered_eq (p q : End) (D : Pair) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (e x y : ℝ) :
    ordered p q D K L e x y =
      if L/K*x < y then (D.greater-D.lesser) *
        (p.k (-I) e x * conj (q.k I e y) - p.k I e x * conj (q.k (-I) e y)) else 0 := by
  have h : -(y/L) < -(x/K) ↔ L/K*x < y := by
    rw [neg_lt_neg_iff,div_lt_div_iff₀ hK hL,div_mul_eq_mul_div,div_lt_iff₀ hK,mul_comm L]
  simp only [ordered,branches_eq,time_split,h,lt_self_iff_false,ite_false]
  ring

private def scale (z : ℂ) (a b : ℝ) : Pair := ⟨z*b,z*a⟩

private lemma projected_scale (p q : End) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (z : ℂ) (a b e r : ℝ) :
    projected p q (scale z a b) K L e r = z * inin p q (L/K) a b e r := by
  have h (x y : ℝ) : -(y/L) < -(x/K) ↔ L/K*x < y := by
    rw [neg_lt_neg_iff,div_lt_div_iff₀ hK hL,div_mul_eq_mul_div,div_lt_iff₀ hK,mul_comm L]
  have v (x y : ℝ) :
      branches p q (scale z a b) (-(x/K)) (-(y/L)) e x y -
        ordered p q (scale z a b) K L e x y =
        z * (contour p q (L/K) a b e x y - commutator p q (L/K) a b e x y) := by
    rw [ordered_eq _ _ _ hK hL,branches_eq,contour,InIn.commutator]
    simp only [scale,time_split,h,add_sub_cancel_right]
    ring
  simp only [projected,v,intervalIntegral.integral_const_mul,inin,subtractions]
  unfold scale
  dsimp only
  ring

private lemma entries (m : ℝ) (z w : ℂ) :
    let D := entry m z w
    let a := normSq (BD.late m)
    let b := normSq (BD.late (-m))
    let Z := conj (BD.late (-m)) * BD.late m * (z*w)
    D false false = scale (conj z*w) a b ∧
    D true true = scale (z*conj w) b a ∧
    D true false = scale Z 1 1 ∧
    D false true = scale (conj Z) 1 1 := by
  simp only [entry,term,index,modeSum,Fintype.sum_unique,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,scale,Pair.mk.injEq,map_mul,ofReal_one,
    ← mul_conj,starRingEnd_self_apply]
  exact ⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,by ring⟩⟩

/-- Reversing the charge at each vertex conjugates its hard coefficients
and reverses its branch. The heavy field still has the same mode. -/
def reverseBranches (p q : End) (D : Pair) (X Y e x y : ℝ) :=
  reduced .collapsed X Y (fun a => conj (p.k (phase (!a)) e x))
    (fun b => q.k (phase b) e y) D

def reverseProjected (p q : End) (D : Pair) (K L : ℝ) : Reg := fun e r =>
  let A := fun x y => reverseBranches p q D (-(x/K)) (-(y/L)) e x y
  let B := fun x y => reverseBranches p q D (-(y/L)) (-(y/L)) e x y
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹, A x y - (A x y - B x y)) +
    (D.lesser*conj (p.ct r) - D.greater*conj (p.ct r)) *
      ((∫ y in r..r⁻¹, q.k (-I) e y) - ∫ y in r..r⁻¹, q.k I e y)

private lemma reverse_entries (m : ℝ) (z w : ℂ) (s t : Bool) :
    (entry m z w (!s) (!t)).greater = conj (entry m z w s t).lesser ∧
    (entry m z w (!s) (!t)).lesser = conj (entry m z w s t).greater := by
  simp only [entry,modeSum,Fintype.sum_unique,map_mul,starRingEnd_self_apply,Bool.not_not]
  constructor <;> ring

lemma reverse_branches (p q : End) (m : ℝ) (z w : ℂ) (s t : Bool) (X Y e x y : ℝ) :
    reverseBranches p q (entry m z w (!s) (!t)) X Y e x y =
    conj (branches p q (entry m z w s t) X Y e x y) := by
  obtain ⟨a,b⟩ := reverse_entries m z w s t
  simp only [reverseBranches,reduce_tree,exchange_sk,QFT.InIn.phase,Bool.not_false,Bool.not_true,
    ite_true,Bool.false_eq_true,ite_false,branches_eq,a,b,InIn.sk]
  split <;> simp only [map_sub,map_add,map_mul,starRingEnd_self_apply] <;> ring

private lemma integral_bar (a b : ℝ) (f : ℝ → ℂ) :
    (∫ x in a..b, conj (f x)) = conj (∫ x in a..b, f x) := by
  rw [intervalIntegral,intervalIntegral,integral_conj,integral_conj,map_sub]

lemma reverse_projected (p q : End) (m : ℝ) (z w : ℂ) (s t : Bool) (K L e r : ℝ) :
    reverseProjected p q (entry m z w (!s) (!t)) K L e r =
      conj (projected p q (entry m z w s t) K L e r) := by
  obtain ⟨a,b⟩ := reverse_entries m z w s t
  simp only [reverseProjected,projected,ordered,sub_sub_cancel,reverse_branches,
    a,b,integral_bar,map_add,map_sub,map_mul,starRingEnd_self_apply]
  ring

/-- Sum over the two signed powers on each end of a single Wightman
line. The factors depending on the chemical potential are the external
scales of the two vertex phases. -/
def trees (α c l m K L ks : ℝ) : Reg := fun e r =>
  let P := fun s => AppendixA.endFromGraphs α c l m (index m s)
  let D := entry m (osc m (ks/K)) (osc m (ks/L))
  let T := osc l (1/K) * conj (osc l (1/L)) *
    (∑ s : Bool, ∑ t : Bool, projected (P s) (P t) (D s t) K L e r)
  let U := conj (osc l (1/K)) * osc l (1/L) *
    (∑ s : Bool, ∑ t : Bool, reverseProjected (P s) (P t) (D (!s) (!t)) K L e r)
  T + U

private lemma phase_div (l : ℝ) {k K L : ℝ} (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    osc l (k/K) * conj (osc l (k/L)) = cis (l*Real.log (L/K)) := by
  rw [← osc_cis]
  simp only [osc,Real.log_div hk.ne' hK.ne',Real.log_div hk.ne' hL.ne',
    Real.log_div hL.ne' hK.ne',← exp_conj,← Complex.exp_add,ix,map_mul,conj_ofReal,conj_I]
  push_cast
  congr 1
  ring

private lemma phase_sum (l m a : ℝ) :
    cis (l*a) * cis (m*a) = cis ((l+m)*a) ∧
    cis (l*a) * conj (cis (m*a)) = cis ((l-m)*a) := by
  have f (x : ℝ) : cis x = Complex.exp (ix x) := by apply Complex.ext <;> simp [cis,ix]
  simp only [f,← exp_conj,← Complex.exp_add,ix,map_mul,conj_ofReal,conj_I]
  push_cast
  constructor <;> congr 1 <;> ring

private lemma phase_power (m : ℝ) {x : ℝ} (hx : 0 < x) :
    osc m x = (x:ℂ)^ix m := by
  rw [osc,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log hx.le,ix,ix,ofReal_mul]
  congr 1
  ring

theorem trees_eq (α c l m : ℝ) {K L ks : ℝ} (hK : 0 < K) (hL : 0 < L) (hs : 0 < ks) :
    trees α c l m K L ks = AppendixA.exchangeFromGraphs α c l m (Real.log (L/K))
      (AppendixA.mixedPower m K L ks) := by
  funext e r
  obtain ⟨a,b,d,f⟩ := entries m (osc m (ks/K)) (osc m (ks/L))
  have v : conj (osc m (ks/K)) * osc m (ks/L) = conj (cis (m*Real.log (L/K))) := by
    rw [← phase_div m hs hK hL,map_mul,starRingEnd_self_apply]
  have h : osc m (ks/K)*osc m (ks/L) = AppendixA.mixedPower m K L ks := by
    rw [phase_power m (div_pos hs hK),phase_power m (div_pos hs hL)]
    rfl
  have hflip (Z : ℂ) : conj (osc l (1/K)) * osc l (1/L) * conj Z =
      conj (osc l (1/K) * conj (osc l (1/L)) * Z) := by
    rw [map_mul,map_mul,starRingEnd_self_apply]
  simp only [trees,reverse_projected,← map_sum,hflip]
  simp only [Fintype.sum_bool,index,ite_true,Bool.false_eq_true,ite_false,a,b,d,f,
    projected_scale _ _ hK hL,AppendixA.exchangeFromGraphs,BD.exchangeEnds,
    Real.exp_log (div_pos hL hK),v,h,phase_div m hs hK hL,phase_div l one_pos hK hL,
    ← (phase_sum l m _).1,← (phase_sum l m _).2]
  apply congrArg (fun z : ℂ => z + conj z)
  ring

/-- Orient the hard pairs from smaller to larger total energy. The common
external normalization is symmetric under this relabelling. -/
def kernels (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) : Reg := fun e r =>
  let K := min (k₁+k₂) (k₃+k₄)
  let L := max (k₁+k₂) (k₃+k₄)
  ↑(AppendixA.legs α Λ k₁ k₂ k₃ k₄) * trees α c l m K L ks e r

theorem kernels_eq (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    kernels α Λ c l m k₁ k₂ k₃ k₄ ks =
      AppendixA.integral α Λ c l m k₁ k₂ k₃ k₄ ks := by
  have hK := add_pos h₁ h₂
  have hL := add_pos h₃ h₄
  funext e r
  rcases le_total (k₁+k₂) (k₃+k₄) with h|h
  · have p := Real.log_nonneg ((one_le_div hK).mpr h)
    simp only [kernels,min_eq_left h,max_eq_right h,trees_eq _ _ _ _ hK hL hs,
      AppendixA.integral,abs_of_nonneg p]
  · have p := Real.log_nonpos (div_pos hL hK).le ((div_le_one hK).mpr h)
    simp only [kernels,min_eq_right h,max_eq_left h,trees_eq _ _ _ _ hL hK hs,
      AppendixA.integral,abs_of_nonpos p,← Real.log_inv,inv_div]
    rw [AppendixA.mixedPower,AppendixA.mixedPower,mul_comm ((↑(ks/(k₃+k₄)):ℂ)^ix m)]

theorem finite (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ)
    (hl : 0 < l) (hm : 0 < m) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Evaluates (kernels α Λ c l m k₁ k₂ k₃ k₄ ks)
      (↑(AppendixA.signal α Λ c l m k₁ k₂ k₃ k₄ ks) : ℂ) := by
  rw [kernels_eq _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ hs]
  exact AppendixA.finite _ _ _ _ _ _ _ _ _ _ ha hΛ hl hm h₁ h₂ h₃ h₄ hs

open MeasureTheory Filter
open scoped Topology

/-! Restore the order-dependent pieces of the tree at the level of
the clock test. Fix the two physical times at each dilation. The four
pairs of indices use the same entry as the rectangular term. -/

def rawOrder (p q : End) (D : Pair) (e : ℝ) (t : ℝ × ℝ) (h : ℝ) :=
  (↑(h^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/h)) * ↑(h*t.2) *
    ordered p q D h 1 e (h*t.1*t.2) t.2

def orderIntegral (p q : End) (D : Pair) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  (∫ t in Ordered.window r, Ordered.test (j+5) (rawOrder p q D e t) h ∂Ordered.planeMeasure) /
    (Ordered.detect (j+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w)))

private lemma test_mul {f g : Wave} (z : ℂ) (eq : ∀ h : ℝ, 0 < h → f h = z*g h)
    (j : ℕ) {h : ℝ} (hh : 0 < h) :
    Ordered.test j f h = z * Ordered.test j g h := by
  induction j generalizing h with
  | zero => exact eq h hh
  | succ j ih =>
    rw [Ordered.test,Ordered.test,ih (by positivity),ih hh]
    ring

private lemma same_order (p : End) (z : ℂ) (a b : ℝ) (j : ℕ) {h : ℝ}
    (hh : 0 < h) (e r : ℝ) :
    orderIntegral p p (scale z a b) j h e r = z * Ordered.orderedTail p j a b h e r := by
  have eq (t : ℝ × ℝ) (x : ℝ) (hx : 0 < x) :
      rawOrder p p (scale z a b) e t x = z*Ordered.raw p a b e t x := by
    simp only [rawOrder,ordered_eq _ _ _ hx one_pos,scale,Ordered.raw,InIn.commutator]
    split <;> ring
  simp only [orderIntegral,Ordered.orderedTail,Ordered.tested,test_mul z (eq _) _ hh,
    integral_const_mul,mul_div_assoc]

private lemma cross_order (p q : End) (z : ℂ) (j : ℕ) {h : ℝ}
    (hh : 0 < h) (e r : ℝ) :
    orderIntegral p q (scale z 1 1) j h e r = 0 := by
  have eq (t : ℝ × ℝ) (x : ℝ) (hx : 0 < x) :
      rawOrder p q (scale z 1 1) e t x = 0*Ordered.raw p 1 1 e t x := by
    simp [rawOrder,ordered_eq _ _ _ hx one_pos,scale]
  simp [orderIntegral,test_mul 0 (eq _) _ hh]

def orderedTrees (α c l m K L ks : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let P := fun s => AppendixA.endFromGraphs α c l m (index m s)
  let D := entry m (osc m (ks/K)) (osc m (ks/L))
  let T := osc l (1/K) * conj (osc l (1/L)) *
    (∑ s : Bool, ∑ t : Bool, orderIntegral (P s) (P t) (D s t) j h e r)
  trees α c l m K L ks e r + (T + conj T)

theorem orderedTrees_eq (α c l m : ℝ) {K L ks : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hs : 0 < ks) (j : ℕ) {h : ℝ} (hh : 0 < h) (e r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    orderedTrees α c l m K L ks j h e r =
    Ordered.exchange (AppendixA.endFromGraphs α c l m (-m)) (AppendixA.endFromGraphs α c l m m)
      l m (Real.log (L/K)) (AppendixA.mixedPower m K L ks) j h e r := by
  obtain ⟨a,b,d,f⟩ := entries m (osc m (ks/K)) (osc m (ks/L))
  have v : conj (osc m (ks/K)) * osc m (ks/L) = conj (cis (m*Real.log (L/K))) := by
    rw [← phase_div m hs hK hL,map_mul,starRingEnd_self_apply]
  simp only [orderedTrees,trees_eq _ _ _ _ hK hL hs,
    Fintype.sum_bool,index,ite_true,Bool.false_eq_true,ite_false,a,b,d,f,
    same_order _ _ _ _ _ hh,cross_order _ _ _ _ hh,v,phase_div m hs hK hL,phase_div l one_pos hK hL,
    AppendixA.exchangeFromGraphs,BD.exchangeEnds,Ordered.exchange,Ordered.offDiagonal_eq,
    Ordered.split_at _ _ _ _ (Real.exp (Real.log (L/K))) _ hh hr hr',
    ← (phase_sum l m _).1,← (phase_sum l m _).2]
  rw [add_add_add_comm,← map_add]
  apply congrArg (fun z : ℂ => z + conj z)
  ring

def orderedKernels (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let K := min (k₁+k₂) (k₃+k₄)
  let L := max (k₁+k₂) (k₃+k₄)
  ↑(AppendixA.legs α Λ k₁ k₂ k₃ k₄) * orderedTrees α c l m K L ks j h e r

variable {α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ}

theorem orderedKernels_eq (α Λ c l m : ℝ) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) (j : ℕ) {h : ℝ} (hh : 0 < h)
    (e r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    orderedKernels α Λ c l m k₁ k₂ k₃ k₄ ks j h e r =
      AppendixA.orderedIntegral α Λ c l m k₁ k₂ k₃ k₄ ks j h e r := by
  have hK := add_pos h₁ h₂
  have hL := add_pos h₃ h₄
  rcases le_total (k₁+k₂) (k₃+k₄) with u|u
  · have p := Real.log_nonneg ((one_le_div hK).mpr u)
    simp only [orderedKernels,min_eq_left u,max_eq_right u,
      orderedTrees_eq _ _ _ _ hK hL hs j hh e r hr hr',AppendixA.orderedIntegral,abs_of_nonneg p]
  · have p := Real.log_nonpos (div_pos hL hK).le ((div_le_one hK).mpr u)
    simp only [orderedKernels,min_eq_right u,max_eq_left u,
      orderedTrees_eq _ _ _ _ hL hK hs j hh e r hr hr',AppendixA.orderedIntegral,abs_of_nonpos p,
      ← Real.log_inv,inv_div]
    rw [AppendixA.mixedPower,AppendixA.mixedPower,mul_comm ((↑(ks/(k₃+k₄)):ℂ)^ix m)]

theorem ordered_finite (j : ℕ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Ordered.EvaluatesOrdered (orderedKernels α Λ c l m k₁ k₂ k₃ k₄ ks j)
      (TeX.collapsedFinite α Λ c l m k₁ k₂ k₃ k₄ ks) := by
  obtain ⟨F,hF,tF⟩ := Paper.FiniteMatch.collapsed_ordered (c := c) j ha hΛ hl hm h₁ h₂ h₃ h₄ hs
  refine ⟨F,fun h hh => (hF h hh).congr ?_,tF⟩
  intro e r hr hr'
  exact (orderedKernels_eq α Λ c l m h₁ h₂ h₃ h₄ hs j hh e r hr hr').symm

theorem ordered_leading (j : ℕ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → Ordered.EvaluatesOrdered
      (orderedKernels α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks j) (↑(A n))) ∧
      Tendsto (fun n : ℝ => n * (A n -
        TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄))) atTop (𝓝 0) := by
  refine ⟨fun n => TeX.collapsedFinite α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks,
    fun n hn => ordered_finite j ha hΛ (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
      h₁ h₂ h₃ h₄ hs,?_⟩
  simpa only [Paper.FiniteMatch.collapsed_eq] using
    AppendixA.leading α Λ c l m k₁ k₂ k₃ k₄ ks hΛ hm hl h₁ h₂ h₃ h₄ hs

end MWZ.FiniteCollapsed
