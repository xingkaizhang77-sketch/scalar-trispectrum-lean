module
public import MWZ.LocalResult

/-! Two independent initial times at a single epsilon and a single
late-time cutoff. Both finite integrals are taken before either limit. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Shared
open MWZ MWZ.Local MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed
abbrev Test := Cutoffs → ℂ
abbrev Matrix := Cutoffs → Test
variable {f g : Test} {F G : Matrix} {x y : ℂ}

lemma add_eval (h : SK.Regular f) (k : SK.Regular g) {e a : ℝ}
    (he : 0<e) (ha : 0<a) (hs : a<1) :
    observation (f+g) e a = observation f e a + observation g e a := by
  have v (t : ℝ) : sampleAt (f+g) a t = sampleAt f a t + sampleAt g a t := by
    unfold sampleAt;split <;> simp
  simp only [observation,InIn.average,v,mul_add]
  rw [intervalIntegral.integral_add (h e a he ha hs) (k e a he ha hs)]
  ring

lemma mul_eval (d : ℂ) (e a : ℝ) :
    observation (d • f) e a = d*observation f e a := by
  have v (t : ℝ) : sampleAt (d • f) a t = d*sampleAt f a t := by
    unfold sampleAt;split <;> simp
  simp only [observation,InIn.average,v,mul_left_comm (weightAt e _) d,intervalIntegral.integral_const_mul]
  ring

def inner (F : Matrix) (e a : ℝ) : Test := fun l => observation (F l) e a
def simultaneous (F : Matrix) : InIn.Reg := fun e a => observation (inner F e a) e a

structure Joint (F : Matrix) (z : ℂ) : Prop where
  left : ∀ w, ∃ x, Reads (F w) x
  right : ∀ e a : ℝ, 0<e → 0<a → a<1 → ∃ y, Reads (inner F e a) y
  limit : Evaluates (simultaneous F) z

lemma Joint.add (h : Joint F x) (k : Joint G y) :
    Joint (fun l r => F l r + G l r) (x+y) := by
  have eq (e a : ℝ) (he : 0<e) (ha : 0<a) (hs : a<1) :
      inner (fun l r => F l r + G l r) e a = inner F e a + inner G e a := by
    funext w
    obtain ⟨_,i⟩ := h.left w
    obtain ⟨_,j⟩ := k.left w
    exact add_eval i.1 j.1 he ha hs
  constructor
  · intro w
    obtain ⟨_,i⟩ := h.left w
    obtain ⟨_,j⟩ := k.left w
    exact ⟨_,i.add j⟩
  · intro e a he ha hs
    obtain ⟨_,i⟩ := h.right e a he ha hs
    obtain ⟨_,j⟩ := k.right e a he ha hs
    rw [eq e a he ha hs]
    exact ⟨_,i.add j⟩
  · obtain ⟨L,t,u⟩ := h.limit.add k.limit
    refine ⟨L,fun e he => (t e he).congr' ?_,u⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha hs
    obtain ⟨_,i⟩ := h.right e a he ha hs
    obtain ⟨_,j⟩ := k.right e a he ha hs
    unfold simultaneous
    rw [eq e a he ha hs,add_eval i.1 j.1 he ha hs]

lemma product (a : Reads f x) (b : Reads g y) :
    Joint (fun l r => f l * g r) (x*y) := by
  have eq (e t : ℝ) : inner (fun l r => f l * g r) e t = (observation g e t) • f := by
    funext l
    change observation (f l • g) e t = observation g e t * f l
    rw [mul_eval,mul_comm]
  constructor
  · exact fun w => ⟨_,b.scale (f w)⟩
  · intro e t _ _ _
    rw [eq]; exact ⟨_,a.scale _⟩
  · apply (a.2.mul b.2).congr
    intro e t _ _
    rw [simultaneous,eq,mul_eval,mul_comm]

lemma crossed_joint {X Y : Cutoffs → Block} {A B : Block} {m : ℝ} (h : SideReads X A m)
    (k : SideReads Y B m) (f : Bool) :
    Joint (fun l r => products m (X l) (Y r) f) (products m A B f) := by
  have c (u : Bool) :
      Joint (fun l r => tensor (column 1 m u (X l)) (column 1 m (!u) (Y r)) f)
        (tensor (column 1 m u A) (column 1 m (!u) B) f) := by
    cases f
    · have t (b : Bool) := Shared.product (col h u b (!b))
        ((col k (!u) (!b) true).add (col k (!u) (!b) false))
      simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
      exact (t true).add (t false)
    · have t (b : Bool) := Shared.product ((col h u b true).add (col h u b false))
        (col k (!u) (!b) b)
      simp only [tensor,ite_true,Fintype.sum_bool]
      exact (t true).add (t false)
  simp only [products,Fintype.sum_bool]
  exact (c true).add (c false)

variable (p : Model) (K : Mom)
theorem local_joint (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (h : mag (K 0) = mag (K 1)) (t : mag (K 2) = mag (K 3)) (z : K 0+K 1=0) (v : K 2+K 3=0)
    (ha : p.α ≠ 0) :
    Joint (pairCut p K) (printedLocal p (mag (K 1)) (mag (K 3))) := by
  have e : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,h,t,show mag (K 3)+mag (K 3) < mag (K 1)+mag (K 1) ↔
      mag (K 3) < mag (K 1) by constructor <;> intro <;> linarith]
  have a (q : Bool) := crossed_joint (X := fp p (K 0) (K 1) q)
    (Y := fp p (K 2) (K 3) (!q)) (A := out p (K 1) q) (B := out p (K 3) (!q)) (m := p.m)
    (read_fp p _ _ q hj h z) (read_fp p _ _ (!q) hl t v) (flipAt K)
  rw [← identify p _ _ hj hl ha,← e]
  unfold pairCut
  simp only [selected,Fintype.sum_bool]
  exact (a true).add (a false)

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H
lemma phase_joint {s : ℝ} (hs : 0<s) (ha : p.α ≠ 0) :
    Joint (diagonal p s (X 0)) (printed p s (X 0)) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have z : mag (X 0 0 + X 0 1) = 0 := by rw [H.zero.1];simp [mag,scalar]
  have t : mag (X 0 2 + X 0 3) = 0 := by rw [H.zero.2];simp [mag,scalar]
  have pair (u q : Bool) : Joint (paired p s (X 0) u q)
      (joinedAt s p.m u (out p (X 0 1) q) (out p (X 0 3) (!q))) := by
    have e := Shared.product ((direct_read p j H.pairs.1 z q u).scale (amplitude s p.m u))
      (direct_read p l H.pairs.2 t (!q) u)
    simp only [sumAt,score,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,
      Pi.smul_apply,smul_eq_mul,mul_assoc] at e
    unfold paired joinedAt sumAt
    exact e
  rw [printed,← both p (X 0 1) (X 0 3) j l ha hs]
  unfold diagonal
  simp only [signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))

theorem simultaneous_signal (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    Joint (Local.four p s (X 0)) (paper p (X 0 1) (X 0 3) s) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have c := local_joint p _ j l H.pairs.1 H.pairs.2 H.zero.1 H.zero.2 ha
  rw [sum_paper]
  exact c.add (phase_joint p H hs ha)

theorem same_regulator (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - Local.four p t (X 0) w w)
      (𝓝[>] 0) (𝓝 (remaining p w (X 0)))) ∧
    (∀ z, Evaluates (simultaneous (Local.four p s (X 0))) z ↔
       z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1)) (mag (X 0 3)) (mag (X 0 3)) s : ℂ)) ∧
    Evaluates (fun e r => simultaneous (Local.four p s (X 0)) e r -
      Ray.rectangle p e r s (mag (X 0 1)) (mag (X 0 3))) 0 := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have t := (simultaneous_signal p H ha hs).limit
  refine ⟨Local.all_soft p H g pot hg,fun z => ⟨fun h => unique_value h t,fun r => r.symm ▸ t⟩,?_⟩
  have v : Evaluates (fun e r => Ray.rectangle p e r s (mag (X 0 1)) (mag (X 0 3)))
      (paper p (X 0 1) (X 0 3) s) := by
    rw [← matched p _ _ j l ha hs]
    exact sewing (A := fun q e r => Ray.dataAt p e r s (mag (X 0 1)) q)
      (B := fun q e r => Ray.dataAt p e r s (mag (X 0 3)) q)
      (X := answer p s (X 0 1)) (Y := answer p s (X 0 3))
      (fun q => ray_side p q j s) (fun q => ray_side p q l s) _
  simpa only [neg_one_mul,← sub_eq_add_neg,sub_self] using t.add (v.scale (-1))
end Shared

