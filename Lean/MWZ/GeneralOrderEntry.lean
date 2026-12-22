module
public import MWZ.GeneralOrderLegs
public import MWZ.GeneralOrderAct
/-! The 7 × 7 products in each charge orientation use the same ordered
kernel. Its jump vanishes on the diagonal, so all terms can pass to
the limiting hard magnitudes and scalar products on the fixed box. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

variable (w : Cutoffs) (p : Model) {i j : ℝ → Vec} {x y : Vec}
  {n : ℕ} {K : Mom} {X : ℝ → Mom}

lemma inside_tag (h : Arm i j x y) (q a : Bool) (z : Tag) :
    Vary (Icc w.a w.b) (fun s => inside w p (i s) (j s) q z a)
      (inside w p x y q z a) := by
  rcases z with b|⟨_|_,b⟩
  · exact varying_act (L := fun s => Split.direct p (i s) (j s) q b)
      w p 0 a (direct w p h q b)
  · exact varying_act (L := fun s => Split.mixed p (i s) (j s) q b)
      w p 0 a (mixed w p h q b)
  · exact varying_act (L := fun s => Split.mixed p (j s) (i s) q b)
      w p 0 a (mixed w p h.swap q b)

lemma vary_against {L : ℝ → Weight n} {R : Weight n} {H : ℝ → Bool → Wave} {J : Bool → Wave}
    (t : Fin n) (h : ∀ a, Vary (box w n) (fun s => L s a) (R a))
    (g : ∀ a, Vary (Icc w.a w.b) (fun s => H s a) (J a)) :
    Tendsto (fun s => against w (L s) t (H s)) pos0 (𝓝 (against w R t J)) := by
  apply tendsto_finsetSum
  intro a _
  exact ((h a).mul ((g (a t)).pull (continuous_apply t) fun _ ht => ht t (mem_univ _))).skInt

lemma outside_tag (h : Arm i j x y) (q : Bool) (z : Tag)
    {H : ℝ → Bool → Wave} {J : Bool → Wave}
    (g : ∀ a, Vary (Icc w.a w.b) (fun s => H s a) (J a)) :
    Tendsto (fun s => outsideTag w p (i s) (j s) q z (H s)) pos0
      (𝓝 (outsideTag w p x y q z J)) := by
  rcases z with b|⟨_|_,b⟩
  · exact vary_against (L := fun s => Split.direct p (i s) (j s) q b)
      w 0 (direct w p h q b) g
  · exact vary_against (L := fun s => Split.mixed p (i s) (j s) q b)
      w 0 (mixed w p h q b) g
  · exact vary_against (L := fun s => Split.mixed p (j s) (i s) q b)
      w 0 (mixed w p h.swap q b) g

def Near (X : ℝ → Mom) (K : Mom) : Prop :=
  Arm (fun s => X s 0) (fun s => X s 1) (K 0) (K 1) ∧
    Arm (fun s => X s 2) (fun s => X s 3) (K 2) (K 3)

lemma wedge_limit (e : Near X K) :
    Tendsto (fun s => wedge w p (X s)) pos0 (𝓝 (wedge w p K)) := by
  simp only [← wedge_eq,Order.entry,earlierEnd]
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun z _ =>
    tendsto_finsetSum _ fun t _ => ?_
  exact outside_tag w p e.2 (!q) t (H := fun s => inside w p (X s 0) (X s 1) q z)
    (fun a => inside_tag w p e.1 q a z)

lemma opp {U : ℝ → Weight n} {Z : Weight n} (t : Fin n) (v : ℝ) (a : Signs n)
    (h : Vary (box w n) (fun s => U s a) (Z a)) :
    Tendsto (fun s => oppositeMoment w v (U s) t a) pos0 (𝓝 (oppositeMoment w v Z t a)) := by
  simp only [← opposite_eq]
  have g : ContinuousOn (fun z : Times n => Bulk.power (Δ (-v)) (z t)) (box w n) :=
    (show ContinuousOn (Bulk.power (Δ (-v))) (Iio 0) from
      fun _ h => (power_deriv _ _ h).continuousAt.continuousWithinAt).comp
        (continuous_apply t).continuousOn fun _ k => (k t (mem_univ _)).2.trans_lt w.hb
  exact (h.mul (Vary.const (compact_box w n) g)).skInt.const_mul _

lemma right_limit (h : Arm i j x y) (q : Bool) (v : ℝ) (z : Tag) :
    Tendsto (fun s => right w p (i s) (j s) q v z) pos0 (𝓝 (right w p x y q v z)) := by
  rcases z with b|⟨_|_,b⟩
  · exact tendsto_finsetSum _ fun a _ => opp (U := fun s => Split.direct p (i s) (j s) q b)
      w 0 v a (direct w p h q b a)
  · exact tendsto_finsetSum _ fun a _ => opp (U := fun s => Split.mixed p (i s) (j s) q b)
      w 0 v a (mixed w p h q b a)
  · exact tendsto_finsetSum _ fun a _ => opp (U := fun s => Split.mixed p (j s) (i s) q b)
      w 0 v a (mixed w p h.swap q b a)

end MWZ.GeneralOrder
