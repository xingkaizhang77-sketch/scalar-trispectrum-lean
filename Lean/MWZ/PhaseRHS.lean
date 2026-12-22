module
public import MWZ.PhaseCompact
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window
variable {n : ℕ} {S : Set ℝ} {w : Cutoffs} {X : ℝ → Mom}
structure Frozen (X : ℝ → Mom) (S : Set ℝ) : Prop where
  cont : ∀ i, ContinuousOn (fun s => X s i) S
  fixed : ∀ i, ∀ s ∈ S, mag (X s i) = mag (X 0 i)

lemma dot (h : Frozen X S) (i j : ℕ) :
    ContinuousOn (fun z : ℝ × Times n => (scalar (X z.1 i) (X z.1 j):ℂ)) (S ×ˢ box w n) := by
  have d : ContinuousOn (fun s => scalar (X s i) (X s j)) S := by
    apply continuousOn_finsetSum
    intro t _
    exact ((continuous_apply t).comp_continuousOn (h.cont i)).mul
      ((continuous_apply t).comp_continuousOn (h.cont j))
  exact continuous_ofReal.comp_continuousOn (d.comp continuous_fst.continuousOn (fun _ ht => ht.1))

lemma extc (h : Frozen X S) (a : Signs n) (i : ℕ) (t : Fin n) (b : Bool) :
    ContinuousOn (fun z : ℝ × Times n => Window.external (X z.1 i) b (a t) (z.2 t))
      (S ×ˢ box w n) := by
  apply ((light_reg (w:=w) a t b (X 0 i)).comp continuous_snd.continuousOn (fun _ (ht : _ ∈ S ×ˢ box w n) => ht.2)).congr
  intro z hz
  simp only [Function.comp_apply,Window.external,h.fixed i _ hz.1]

lemma plain (p : Model) (a : Signs n) (t : Fin n) (k : Source) :
    ContinuousOn (fun z : ℝ × Times n => ins p k (a t) (z.2 t)) (S ×ˢ box w n) :=
  (insertion_reg p a t k).comp continuous_snd.continuousOn (fun _ ht => ht.2)

def unitVec : Vec := ![1,0,0]
lemma factor_one : scalar unitVec unitVec = 1 := by simp [scalar,unitVec,Fin.sum_univ_succ]

lemma ch (p : Model) (h : Frozen X S) (a : Signs n) (i j : ℕ) (t : Fin n)
    (q : Bool) (b : Option Bool) :
    ContinuousOn (fun z : ℝ × Times n =>
      ins p (.charged q b (X z.1 i) (X z.1 j)) (a t) (z.2 t)) (S ×ˢ box w n) := by
  rcases b with _|(_|_)
  · exact plain p a t (.charged q none unitVec unitVec)
  · exact plain p a t (.charged q (some false) unitVec unitVec)
  · apply ((plain p a t (.charged q (some true) unitVec unitVec)).mul (dot h i j)).congr
    intro z _
    simp [ins,Window.factor,fac,factor_one]
    ring

lemma neut (p : Model) (h : Frozen X S) (a : Signs n) (i j : ℕ) (t : Fin n)
    (b : Bool) : ContinuousOn (fun z : ℝ × Times n =>
      ins p (.neutral b (X z.1 i) (X z.1 j)) (a t) (z.2 t)) (S ×ˢ box w n) := by
  cases b
  · exact plain p a t (.neutral false unitVec unitVec)
  · apply ((plain p a t (.neutral true unitVec unitVec)).mul (dot h i j)).congr
    intro z _
    simp [ins,Window.factor,fac,factor_one]
    ring

def four : Pick → Bool
  | .a .. | .b .. | .c _ _ false | .d .. | .e .. => true
  | _ => false
set_option maxHeartbeats 1200000 in
theorem four_cont (p : Model) (w : Cutoffs) (h : Frozen X S) (c : IsCompact S)
    (q : Bool) (d : Pick) (kind : four d = true) (ok : ∀ x ∈ S, d.regular (X x)) :
    ContinuousOn (fun x => d.finish w p (X x) q) S := by
  cases d with
  | a x y =>
    apply averaged _ c
    intro a
    exact ((((((continuousOn_const.mul (ch p h a 0 1 0 q x)).mul (ch p h a 2 3 1 (!q) y)).mul
      (extc h a 0 0 _)).mul (extc h a 1 0 _)).mul (extc h a 2 1 _)).mul (extc h a 3 1 _)).mul
      (propagating p ((h.cont 0).add (h.cont 1)) ok a 0 1)
  | b x y =>
    apply averaged _ c
    intro a
    exact ((((((((continuousOn_const.mul (ch p h a 0 1 0 q x)).mul (plain p a 1 .current)).mul
      (plain p a 2 (.mixing (!q) y))).mul (extc h a 0 0 _)).mul (extc h a 1 0 _)).mul
      (extc h a 2 1 _)).mul (extc h a 3 2 _)).mul
      (propagating p ((h.cont 0).add (h.cont 1)) (fun t u => (ok t u).1) a 0 1)).mul
      (propagating p (h.cont 3) (fun t u => (ok t u).2) a 1 2)
  | c x y b =>
    cases b
    · apply averaged _ c
      intro a
      simp only [rhsC,Bool.false_eq_true,ite_false,add_zero]
      exact ((((((((plain p a 0 .current).mul (plain p a 1 .current)).mul
        (plain p a 2 (.mixing q x))).mul (plain p a 3 (.mixing (!q) y))).mul
        (extc h a 0 0 true)).mul (extc h a 1 2 x)).mul (extc h a 2 1 true)).mul (extc h a 3 3 y)).mul
        (((propagating p ((h.cont 0).add (h.cont 1)) (fun t u => (ok t u).1) a 0 1).mul
        (propagating p (h.cont 1) (fun t u => (ok t u).2.1) a 0 2)).mul
        (propagating p (h.cont 3) (fun t u => (ok t u).2.2.1) a 1 3))
    · contradiction
  | d y =>
    apply averaged _ c
    intro a
    exact ((((((continuousOn_const.mul (plain p a 0 (.contact q))).mul (plain p a 1 (.mixing (!q) y))).mul
      (extc h a 0 0 false)).mul (extc h a 1 0 false)).mul (extc h a 2 0 false)).mul (extc h a 3 1 y)).mul
      (propagating p (h.cont 3) ok a 0 1)
  | e b x y =>
    apply averaged _ c
    intro a
    exact ((((((((continuousOn_const.mul (neut p h a 0 1 0 b)).mul (plain p a 1 (.mixing q x))).mul
      (plain p a 2 (.mixing (!q) y))).mul (extc h a 0 0 (!b))).mul (extc h a 1 0 (!b))).mul
      (extc h a 2 1 x)).mul (extc h a 3 2 y)).mul
      (propagating p (h.cont 2) (fun t u => (ok t u).1) a 0 1)).mul
      (propagating p (h.cont 3) (fun t u => (ok t u).2) a 0 2)
  | _ => contradiction
end MWZ.Probe
