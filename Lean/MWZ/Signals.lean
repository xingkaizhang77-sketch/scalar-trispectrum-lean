module
public import MWZ.Integrals
public import MWZ.Higher
public import MWZ.Action
public import Clock.Paper
public import MWZ.Measured
public import MWZ.Classification

/-! The input to this step is the projected tree. The soft projection fixes
the endpoint prescription. Bulk reductions are proved in Clock.Triangle. The external legs, including
their integrals when factorized, are absorbed into the two effective vertices.
Their permutation factors are still computed by the connected Wick expansion. -/
open Complex Clock Clock.InIn Clock.Paper QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ

def leftFactor : Route → ℂ | .single => 6 | _ => 2
def rightFactor : Route → ℂ | .collapsed => 2 | _ => 1

/-- Stripped vertices with the Bose factorials of ξ² or ξ³ still present.
The clock projection supplies the two Wightman entries. -/
def reduced (d : Route) (x y : ℝ) (P Q : Bool → ℂ) (D : Pair) :=
  ∑ a : Bool, ∑ b : Bool, tree d x y a b (P a / leftFactor d) (Q b / rightFactor d)
    (fun _ _ => 1) D

lemma reduce_tree (d : Route) (x y : ℝ) (P Q : Bool → ℂ) (D : Pair) :
    reduced d x y P Q D = Modes.exchange (decide (y < x)) D.greater D.lesser P Q := by
  unfold reduced Modes.exchange
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [evaluate]
  cases d <;> simp [legs, line, count, leftFactor, rightFactor] <;> ring

/-- Folding external contractions into the vertices is exact at fixed routing. -/
lemma fold_legs (d : Route) (x y : ℝ) (V W : ℂ) (K : Legs) (D : Pair) :
    (∑ a : Bool, ∑ b : Bool, tree d x y a b V W K D) =
    reduced d x y
      (fun a => leftFactor d * V * K 0 a * K 1 a * (if d = .single then K 2 a else 1))
      (fun b => rightFactor d * W * (match d with
        | .collapsed => K 2 b * K 3 b | .single => K 3 b | .squeezed => K 2 b)) D := by
  rw [reduce_tree, Modes.exchange]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [evaluate]
  cases d <;> simp [legs, line, count, leftFactor, rightFactor] <;> ring

/-- Isolate the local difference-frequency term at unit external phase. -/
def localGraph (p : End) (m : ℝ) : Reg := fun e r =>
  let l := normSq (BD.late m)
  let g := normSq (BD.late (-m))
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹,
    reduced .collapsed (-x) (-y) (fun a => p.k (phase a) e x)
      (fun b => conj (p.k (phase (!b)) e y)) ⟨g,l⟩ -
    commutator p p 1 l g e x y) + subtractions p p l g e r

lemma localGraph_eq (p : End) (m : ℝ) :
    localGraph p m = inin p p 1 (normSq (BD.late m)) (normSq (BD.late (-m))) := by
  funext e r
  simp only [localGraph, reduce_tree, neg_lt_neg_iff, Modes.exchange_sk, inin,
    contour, one_mul, phase, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]

def four (α c l m : ℝ) : Reg := fun e r =>
  let T := localGraph (Paper.hard α c l m (-m)) m e r
  ↑(8*m/Real.pi)*(T+conj T)

/-- A projected soft leg has lost its θ functions. With the hard endpoint
later, the Wightman coefficient depends only on the soft branch. -/
def softGraph (d : Route) (P : Bool → ℂ) (B : ℂ → ℂ) (m : ℝ) :=
  reduced d 0 (-1) P (fun b => I * B (phase b)) ⟨BD.late (-m), conj (BD.late m)⟩

lemma softGraph_eq (d : Route) (P : Bool → ℂ) (B : ℂ → ℂ) (m : ℝ) :
    softGraph d P B m =
      (I * (P true - P false)) *
      (conj (BD.late m) * B (-I) - BD.late (-m) * B I) := by
  rw [softGraph, reduce_tree]
  simp [Modes.exchange, phase, propagator]
  ring

/-- The two soft interactions and the effective hard pair in the squeezed diagram. -/
def three (α c l m : ℝ) : Reg := fun e r =>
  let p := Paper.hard α c l m (-m)
  softGraph .squeezed (fun a => -p.raw (phase a) e r)
    (fun j => BD.branch l m j e + BD.dotBranch α (1-c) l m j e) m

lemma three_eq (α c l m : ℝ) : three α c l m = Paper.squeezed α c l m := by
  funext e r
  simp only [three, softGraph_eq, Paper.squeezed, BD.both, BD.softSK, BD.dotSK,
    neg_neg, phase, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- Project the quartic vertex and both soft insertions before summing the other graphs. -/
def diagramD (α c l m r t u e a : ℝ) :=
  softGraph .single
    (fun b => I * InIn.hard (l-m) (InIn.three r t u) (phase b) e a / (r*t*u:ℂ))
    (fun j => BD.branch l m j e + BD.dotBranch α (1-c) l m j e) m

lemma diagramD_eq (α c l m r t u e a : ℝ) (ha : α ≠ 0) (he : 0 < e) :
    diagramD α c l m r t u e a =
      c * BD.softSK l m (-m) e * quartic (l-m) r t u e a := by
  have mix := both_eq α c l m e ha he
  rw [← mix, diagramD, softGraph_eq]
  simp only [quartic, BD.both, BD.softSK, BD.dotSK, neg_neg, phase, ite_true,
    Bool.false_eq_true, ite_false]
  rw [show ∀ p q w : ℂ, I * (I*p/w - I*q/w) = (q-p)/w from by
    intro p q w; ring_nf; simp [I_sq]]
  ring

/-- The same two primitives as in the finite triangle reduction, with
the soft line evaluated by the tree and both mixing insertions. -/
def single (α c l m r t u : ℝ) (H : ℂ) : Reg := fun e a =>
  Bulk.sum (Paper.routed α c l m (-m) (diagramD α c l m r t u e a)
    (BD.both α (1-c) l m (-m) e*H))

lemma single_eq (α c l m r t u e a : ℝ) (H : ℂ) (ha : α ≠ 0) (he : 0 < e) :
    single α c l m r t u H e a = Paper.singleSoft α c l m r t u H e a := by
  simp only [single, diagramD_eq α c l m r t u e a ha he, Paper.singleSoft,
    both_eq α c l m e ha he]

/-- Coefficients of the charged orientation, in the same units as the
projected integrals. The two identical light slots in (b) and (e)
are counted by the Wick graph enumerator. -/
def Couplings (c : ℂ) : Prop :=
  ∀ α Λ l h P X D J : ℂ,
    let d := 1-c
    let n : ℂ := (Higher.graphs [1,1,3,4] Higher.b).length
    let m : ℂ := (Higher.graphs [1,1,3,4] Higher.e).length
    Action.mixing c α Λ l P 0 0 (α*h) X D 1 0 =
      P/Λ*α*Bulk.source d l h X D ∧
    n*Action.cubic c α Λ l P 0 0 (α*h) X 0 J 1 0 =
      P/Λ^2*α*Bulk.charged d h (X^2) J ∧
    Action.cubic c α Λ l 0 0 0 0 0 D 0 1 1 = Bulk.cubic d l/Λ*D ∧
    m*Action.quartic c α Λ 0 0 0 J 1 1 = Bulk.quartic d/Λ^2*J ∧
    6*Action.quartic c α Λ P 0 X 0 1 0 = I*α/Λ^3*P*X^3

theorem couplings (c : ℂ) : Couplings c := by
  intro α Λ l h P X D J d n m
  have hn : n = 2 := by unfold n;rw [Higher.trees_b];norm_num
  have hm : m = 2 := by unfold m;rw [Higher.trees_e];norm_num
  rw [hn,hm]
  unfold d Action.mixing Action.cubic Action.quartic Bulk.source Bulk.charged
    Bulk.cubic Bulk.quartic
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

section
open Classification QFT.Wick
/-- The Taylor support, leading order and exchange classes before choosing
a momentum assignment. Charge reversal and relabelling are quotiented out. -/
def ExchangeClasses : Prop :=
  (∀ (d : Classification.Data) (ρ x S T : ℂ), d.Λ ≠ 0 →
    HasSum (fun i => d.term ρ x S T i .pos + d.term ρ x S T i .neg +
      d.term ρ x S T i .pair + (x/d.Λ)^(i+1) * ρ^2 * d.contact i) (d.allLight ρ x S T)) ∧
  ∀ {n : ℕ} (e : List ℕ) (v : Fin n → List ℕ), (∀ x ∈ e, x < 5) →
    (∀ i, allowed (profile (v i))) → ∀ p : Partners (word e v),
    p ∈ Higher.rule.select 0 (word e v) →
    let X := profiles v
    (∃ k : ℕ, (X.map degree).sum = 2+2*k) ∧
    (1 < n → (X.map degree).sum = 2 →
      (e.length = 3 → SameClass X (profiles (pair .squeezed)) ∨
        SameClass X (profiles Higher.bis)) ∧
      (e.length = 4 → SameClass X (profiles (pair .collapsed)) ∨
        SameClass X (profiles Higher.b) ∨ SameClass X (profiles Higher.c) ∨
        SameClass X (profiles (pair .single)) ∨ SameClass X (profiles Higher.e)))

theorem exchange_classes : ExchangeClasses :=
  ⟨Classification.Data.full_expansion,fun e v he hv _ h =>
    ⟨leading_order e v he hv h,fun hn hα => exchanges e v hn he hv hα h⟩⟩
end

/-- All three readouts from the projected Wick trees, using the three physical
hard routings of (B.14) in the single-soft signal. -/
theorem clocks (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    ExchangeClasses ∧ Couplings c ∧ Reductions α c ∧ PairLimits α c l m ∧ Individual α c l m ∧
    SoftLines c l m ∧ OrderedLimit α c l m ∧
    leadingValue (fun n => four α c (n*l) (n*m)) (fun _ z => z.re)
      (TeX.collapsed c l m) ∧
    leadingValue (fun n => three α c (n*l) (n*m)) (fun n z => n^4*normSq z)
      (Real.pi^2*l/(16*m*(l^2-m^2)^2) * (TeX.squeezed c l m)^2) ∧
    (∀ r t u : ℝ, 0 < r → 0 < t → 0 < u → r+t+u=1 →
      2*r < 1 → 2*t < 1 → 2*u < 1 →
      let H := fun n => Bulk.SK.abel (Dyson.measuredLine (n*l) (n*m) r t u)
      (∀ n : ℝ, 0 < n → Evaluates (Dyson.measuredLine (n*l) (n*m) r t u) (H n)) ∧
      leadingValue (fun n => single α c (n*l) (n*m) r t u (H n)) (fun n z => n^2*normSq z)
        (Real.pi^2*l/(m*(l+m)^2) * (TeX.singleSoft c l m r t u)^2)) := by
  obtain ⟨reductions,hp,hi,hline,ho,hc,hs,ht⟩ := Paper.clocks α c l m ha hm hl
  refine ⟨exchange_classes,couplings c,reductions,hp,hi,hline,ho,?_,?_,?_⟩
  · have he (l m : ℝ) : four α c l m = Paper.collapsed α c l m := by
      funext e r
      simp only [four, localGraph_eq, Paper.collapsed]
    simpa only [he] using hc
  · simp only [three_eq]
    exact hs
  · intro r t u hr ht' hu eq ar at' au H
    have g (n : ℝ) (hn : 0 < n) :=
      Dyson.measuredLine_eval hr ht' hu (mul_pos hn hm).ne' ((hi r t u hr ht' hu eq ar at' au).1 n hn)
    have eH (n : ℝ) (hn : 0 < n) : H n = Bulk.SK.physical l m r t u n :=
      Bulk.SK.abel_eq (g n hn)
    refine ⟨fun n hn => by rw [eH n hn]; exact g n hn,?_⟩
    obtain ⟨A,ev,lim⟩ := ht r t u hr ht' hu eq ar at' au
    refine ⟨A,?_,lim⟩
    intro n hn
    obtain ⟨L,hi,hL⟩ := ev n hn
    refine ⟨L,?_,hL⟩
    intro e he
    dsimp only
    rw [show single α c (n*l) (n*m) r t u (H n) e =
      Paper.singleSoft α c (n*l) (n*m) r t u (H n) e
      from funext fun a => single_eq _ _ _ _ _ _ _ _ _ _ ha he]
    rw [eH n hn]
    exact hi e he

end MWZ
