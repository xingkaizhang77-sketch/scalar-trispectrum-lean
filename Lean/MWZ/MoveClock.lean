module
public import MWZ.MoveData
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {i j k l : Vec} {ks : ℝ}

lemma sewing {A B : Bool → ℝ → ℝ → Data} {X Y : Bool → Data}
    (a : ∀ q b d, Evaluates (fun e r => A q e r b d) (X q b d))
    (b : ∀ q c d, Evaluates (fun e r => B q e r c d) (Y q c d)) (f : Bool) :
    Evaluates (fun e r => ∑ q : Bool, tensor (A q e r) (B (!q) e r) f)
      (∑ q : Bool, tensor (X q) (Y (!q)) f) := by
  have z (q : Bool) :
      Evaluates (fun e r => tensor (A q e r) (B (!q) e r) f) (tensor (X q) (Y (!q)) f) := by
    cases f
    · have d (t : Bool) := (a q t (!t)).mul ((b (!q) (!t) true).add (b (!q) (!t) false))
      simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
      exact (d true).add (d false)
    · have d (t : Bool) := ((a q t true).add (a q t false)).mul (b (!q) (!t) t)
      simp only [tensor,ite_true,Fintype.sum_bool]
      exact (d true).add (d false)
  simp only [Fintype.sum_bool]
  exact (z true).add (z false)

def joined (ks : ℝ) (i j k l : Vec) (e r : ℝ) :=
  ∑ q : Bool, tensor (realSide p ks i j q e r) (realSide p ks k l (!q) e r)
    (decide (mag l < mag j))

variable (hj : 0 < mag j) (hl : 0 < mag l) (ij : mag i = mag j) (kl : mag k = mag l) (hs : 0 < ks)
include hj hl ij kl hs
theorem transfer :
    Evaluates (fun e r => joined p ks i j k l e r -
      Ray.rectangle p e r ks (mag j) (mag l)) 0 := by
  have t := sewing (A := realSide p ks i j) (B := realSide p ks k l)
    (X := answer p ks j) (Y := answer p ks l)
    (fun q => real_side p q hj ij hs) (fun q => real_side p q hl kl hs) (decide (mag l < mag j))
  have u := sewing (A := fun q e r => Ray.dataAt p e r ks (mag j) q)
    (B := fun q e r => Ray.dataAt p e r ks (mag l) q)
    (X := answer p ks j) (Y := answer p ks l)
    (fun q => ray_side p q hj ks) (fun q => ray_side p q hl ks) (decide (mag l < mag j))
  have c := t.add (u.scale (-1))
  simp only [neg_one_mul,add_neg_cancel,← sub_eq_add_neg] at c
  exact c

def measured (ks : ℝ) (i j k l : Vec) (n : ℕ) (h : ℝ) : InIn.Reg := fun e r =>
  joined p ks i j k l e r + Ray.tail p e r (mag j) (mag l) n h

theorem replace (n : ℕ) (x : ℂ)
    (H : Ordered.EvaluatesOrdered (Ray.clockIntegral p ks (mag j) (mag l) n) x) :
    Ordered.EvaluatesOrdered (measured p ks i j k l n) x := by
  obtain ⟨F,a,b⟩ := H
  refine ⟨F,fun h hh => ?_,b⟩
  have z := (a h hh).add (transfer p hj hl ij kl hs)
  rw [add_zero] at z
  apply z.congr
  intro e r _ _
  unfold Ray.clockIntegral measured
  ring

theorem finite (ha : p.α ≠ 0) (n : ℕ) :
    Ordered.EvaluatesOrdered (measured p ks i j k l n)
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) (mag l) (mag l) ks) :=
  replace p hj hl ij kl hs n _ (Ray.clock_finite p hj hl hs ha n)

theorem large (n : ℕ) (α Λ c L M : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < M) (hL : M < L)
    (family : ℝ → Model)
    (h : ∀ d, 0 < d → (family d).α = α ∧ (family d).Λ = Λ ∧ (family d).c = c ∧
      (family d).l = d*L ∧ (family d).m = d*M) :
    ∃ A : ℝ → ℝ, (∀ d : ℝ, 0 < d → Ordered.EvaluatesOrdered
      (measured (family d) ks i j k l n) (A d : ℂ)) ∧
      Tendsto (fun d : ℝ => d*(A d -
      TeX.collapsedWave α Λ c (d*L) (d*M) (mag j+mag j) (mag l+mag l)
        (mag j*mag j*mag l*mag l))) atTop (𝓝 0) := by
  obtain ⟨A,a,b⟩ := Ray.clock_large hj hl hs n α Λ c L M ha hΛ hm hL family h
  exact ⟨A,fun d hd => replace (family d) hj hl ij kl hs n _ (a d hd), b⟩
end MWZ.Moving
