module
public import MWZ.MeanTwo
public import MWZ.MeanShared
/-! Common Abel parameter and common late surface. The two initial
cutoffs are averaged separately; no diagonal mean is substituted. -/
open Complex Set Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Local MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Order MWZ.Probe Shared
variable {F G : Matrix} {x y : ℂ}

lemma twice_neg (h : Twice F x) : Twice (fun l r => - F l r) (-x) := by
  obtain ⟨A,k,v⟩ := h
  refine ⟨(-1:ℂ) • A,fun l => ?_,?_⟩
  · change Reads (- F l) _
    simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul,neg_one_smul,Pi.neg_apply] using (k l).scale (-1)
  · simpa only [neg_one_mul] using v.scale (-1)

lemma minus (h : Double F x) (k : Double G y) :
    Double (fun l r => F l r - G l r) (x-y) := by
  simp only [sub_eq_add_neg]
  exact h.add ⟨twice_neg k.1,twice_neg k.2⟩

lemma minus_joint (h : Joint F x) (k : Joint G y) :
    Joint (fun l r => F l r - G l r) (x-y) := by
  have n : Joint (fun l r => (-1:ℂ) * G l r) ((-1)*y) := by
    have eq (e t : ℝ) : inner (fun l r => (-1:ℂ)*G l r) e t = (-1:ℂ) • inner G e t := by
      funext l
      exact mul_eval _ _ _
    constructor
    · intro w
      obtain ⟨_,i⟩ := k.left w
      exact ⟨_,i.scale _⟩
    · intro e t he ht hs
      obtain ⟨_,i⟩ := k.right e t he ht hs
      rw [eq]
      exact ⟨_,i.scale _⟩
    · apply (k.limit.scale (-1)).congr
      intro e t _ _
      unfold simultaneous
      rw [eq,mul_eval]
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add n

variable (p : Model) (K : Mom)

theorem joint (h1 : 0 < mag (K 1)) (h3 : 0 < mag (K 3))
    (e : mag (K 2) = mag (K 3)) (z : K 2 + K 3 = 0) (hlam : 0 < p.l) (rev : Bool) :
    Joint (fun l r => if rev then Trace.signal p K h1 r.a l else Trace.signal p K h1 l.a r)
      (Trace.harmonics p K) := by
  have c (q : Bool) := from_past p h1 q hlam
  have v (q : Bool) : SideReads (fp p (K 2) (K 3) (!q)) (out p (K 3) (!q)) p.m :=
    read_fp p _ _ (!q) h3 e z
  have f : Trace.harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p h1 h3]
    simp only [Trace.harmonics,Trace.mode,Flux.exact_phase p h1 h3]
  rw [f]
  cases rev
  · simp only [Trace.signal,Flux.combine,Flux.total,Fintype.sum_bool,Bool.false_eq_true,ite_false]
    exact (crossed_joint (c true) (v true) false).add (crossed_joint (c false) (v false) false)
  · simp only [Trace.signal,Flux.combine,Flux.total,Fintype.sum_bool,ite_true,← reverse_product]
    exact (crossed_joint (v true) (c true) true).add (crossed_joint (v false) (c false) true)
end MWZ.Mean
