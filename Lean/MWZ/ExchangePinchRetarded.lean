module
public import MWZ.ExchangePinchGuard
/-! The paired retarded response admits the differentiated regulator.
We use the two low tails for the recurrence and the nonzero total
frequency for every resulting monomial. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.ExchangeCarrier MWZ.ExchangeAbel MWZ.ExchangeCharged MWZ.Spectrum

variable {k f w N : Wave} {z D : ℂ} {U V F H : ℝ → Wave} {B C : ℝ}

lemma low_guard (u : Growth (U 0) (3/2) C) (v : Growth (V 0) (3/2) B)
    (h : Phase f) {w : ℂ} (hw : w.re=0) (hz : z.re= -2) {n : ℕ} (hn : n≤1) :
    Guard (fun t => exp (f 0*t) * (U 0 t * past n z w (V 0) t)) := by
  have lift {W : Wave} {l k : ℝ} (s : Growth W (3/2) l) (j : l≤k) : Growth W (3/2) k :=
    ⟨s.cont,s.pos.trans j,fun t ht => (s.bound t ht).trans
      (mul_le_mul_of_nonneg_right j (Real.rpow_nonneg (neg_pos.mpr (neg ht)).le _))⟩
  apply rest_guard ((continuous_const.mul continuous_ofReal).cexp.continuousOn.mul
    (u.cont.mul (regular_past v hn hz hw))) (C:=(max C B)^2*(2/5))
  intro x hx
  simp only [Pi.mul_apply];rw [norm_mul,h.unit,one_mul]
  exact product_bound (lift u (le_max_left _ B)) (lift v (le_max_right C _)) hn hz hw hx

lemma ret_guard (g : Green U V k D C) (h : Phase f) (d : Phase w) (hz : z.re= -2)
    (hs : f 0 + w 0 ≠ 0) (n : ℕ) :
    Guard (fun x => exp (f 0*x) * ret k D z w U V n 0 x) := by
  have b (i : ℕ) (hi : i≤1) :
      Guard (fun x => exp (f 0*x) * ret k D z w U V i 0 x) := by
    apply ((low_guard (g.left.size 0) (g.right.size 0) h (d.imag 0) hz hi).sub
      (low_guard (g.right.size 0) (g.left.size 0) h (d.imag 0) hz hi)).change
    intro t _
    interval_cases i <;> simp only [ret,ExchangeCharged.value,mul_sub]
  induction n using Nat.twoStepInduction with
  | zero => exact b 0 (by decide)
  | one => exact b 1 (by decide)
  | more n i j =>
    have m := mono_guard n (hz.trans_le (by norm_num)) ((h.plus d).imag 0) hs
    apply (((m.sub (i.scale (low n z D))).sub (j.scale (mid n z (w 0)))).scale
      ((k 0)^2+(w 0)^2)⁻¹).change
    intro t ht
    rw [ret_step g 0 t (neg ht)]
    simp only [pw,add_mul,exp_add]
    ring

structure Both (U V : ℝ → Wave) (f : Wave) (F : ℝ → Wave) : Prop where
  left : Takes U F
  right : Takes V F
  guard : Guard (Wedge U V F f 0)

lemma Both.plus (s : Both U V f F) (t : Both U V f H) :
    Both U V f (fun q y => F q y + H q y) := by
  obtain ⟨l,l'⟩ := s.left.plus t.left
  obtain ⟨r,r'⟩ := s.right.plus t.right
  refine ⟨l,r,(s.guard.add t.guard).change ?_⟩
  intro x hx
  simp only [Wedge,l' 0 x hx,r' 0 x hx]
  ring

lemma Both.scale (s : Both U V f F) (d : Tendsto N pos0 (𝓝 (N 0))) :
    Both U V f (fun q y => N q * F q y) := by
  obtain ⟨l,l'⟩ := s.left.scale d
  obtain ⟨r,r'⟩ := s.right.scale d
  refine ⟨l,r,(s.guard.scale (N 0)).change ?_⟩
  intro x hx
  simp only [Wedge,l' 0 x hx,r' 0 x hx]
  ring

lemma Both.change (s : Both U V f F) (d : ∀ q t, t<0 → F q t = H q t) :
    Both U V f H := by
  obtain ⟨l,l'⟩ := s.left.equal d
  obtain ⟨r,r'⟩ := s.right.equal d
  refine ⟨l,r,s.guard.change ?_⟩
  intro x hx
  simp only [Wedge,l' 0 x hx,r' 0 x hx]

lemma Both.mono (g : Ready U V k D C) (h : Phase f) (d : Phase w) (hz : z.re= -2)
    (hn : ∀ q, k q ^ 2 + w q ^ 2 ≠ 0) (hs : f 0 + w 0 ≠ 0) (n : ℕ) :
    Both U V f (fun q => pw n z (w q)) := by
  obtain ⟨l,l'⟩ := primitive_mode g.left g.u g.scale d hz hn n
  obtain ⟨r,r'⟩ := primitive_mode g.right g.v g.scale d hz hn n
  refine ⟨l,r,(ret_guard g.toGreen h d hz hs n).change ?_⟩
  intro x hx
  simp only [ret,Wedge,l' 0 x hx,r' 0 x hx]

lemma Both.residue (g : Ready U V k D C) (h : Phase f) (res : Residue F B) :
    Both U V f F := by
  obtain ⟨l,l'⟩ := primordial g.left res
  obtain ⟨r,r'⟩ := primordial g.right res
  have s := low_guard (g.left.size 0) ((g.right.decay res).size 0) h
    (w:=0) rfl (z:=-2) (by norm_num) (n:=1) le_rfl
  have t := low_guard (g.right.size 0) ((g.left.decay res).size 0) h
    (w:=0) rfl (z:=-2) (by norm_num) (n:=1) le_rfl
  refine ⟨l,r,(s.sub t).change ?_⟩
  intro x hx
  rw [Wedge,l' 0 x hx,r' 0 x hx,mul_sub]

theorem strong (g : Ready U V k D C) (h : Phase f) (d : Phase w)
    (hn : ∀ q, k q ^ 2 + w q ^ 2 ≠ 0) (hs : f 0 + w 0 ≠ 0) :
    Stable (Both U V f) w where
  add := Both.plus
  change := Both.change
  rest := Both.residue g h
  basis hz hN n := (Both.mono g h d hz hn hs n).scale hN

end MWZ.ExchangePinch
