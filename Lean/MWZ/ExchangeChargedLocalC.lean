module
public import MWZ.ExchangeChargedCompact
public import MWZ.ExchangeChargedWeight
/-! Local hard-current solution of graph (c), with the other hard line
kept at its actual physical (post-limit) mode. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t : ℝ → ℝ} {i : ℝ → Vec} {d D : ℝ}
  {F U : ℝ → Wave}

theorem localC (hp : Physical p P) (a : Bool) (hd : 0<d)
    (hh : Range h d D) (ht : Range t d D) (hi : Range (fun q => mag (i q)) d D) :
    Local p a h (inputC p t i) := by
  have y := (hh.scales hd).pos
  have u (q) := (field_reg p a (y q)).1
  have v (q) := (field_reg p a (y q)).2
  have j (x) (hx : x<0) := field_tends p a hd hh hx
  have f (b) := quadC hp b hd ht hi
  obtain ⟨M,m,w⟩ := field_bound p
  have A := safePiece (f a) m v (fun x hx => (j x hx).2) (fun q x hx => (w a _ (y q) _ hx).2)
  have B := safePiece (f (!a)) m u (fun x hx => (j x hx).1) (fun q x hx => (w a _ (y q) _ hx).1)
  have C := safePiece ((f a).sub (f (!a))) m u (fun x hx => (j x hx).1)
    (fun q x hx => (w a _ (y q) _ hx).1)
  refine ⟨fun b => (f b).reg,C.int,C.moves _ neg_one_lt_zero,?_,?_,?_⟩
  · intro q
    exact ((u q).mul (regular_primitive (A.reg q))).add
      ((v q).mul ((C.regular q).sub (regular_primitive (B.reg q))))
  · obtain ⟨X,g⟩ := A.bounded
    obtain ⟨Y,s⟩ := B.bounded
    obtain ⟨Z,e⟩ := C.bounded
    refine ⟨M*(X+X) + M*(Z + (Y+Y)), fun q x hx => ?_⟩
    have k := w a _ (y q) _ hx.2
    have l : M * (-x)^(3/2:ℝ) ≤ M := mul_le_of_le_one_right m
      (Real.rpow_le_one (neg_pos.mpr hx.2).le (by linarith [hx.1]) (by norm_num))
    have hx' : x ∈ Ico (-1:ℝ) 0 := ⟨hx.1.le,hx.2⟩
    have o : (-1:ℝ) ∈ Ico (-1:ℝ) 0 := ⟨le_rfl,neg_one_lt_zero⟩
    have k₁ := (norm_sub_le _ _).trans (add_le_add (g q _ o) (g q _ hx'))
    have k₂ := (norm_sub_le _ _).trans (add_le_add (s q _ o) (s q _ hx'))
    simp only [base,latePiece,L,R,A.rewrite q hx.2,B.rewrite q hx.2]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le_of_le (k.1.trans l) k₁)
      (norm_mul_le_of_le (k.2.trans l) ((norm_sub_le _ _).trans
        (add_le_add (e q _ hx') k₂))))
  · intro x hx
    simp only [base,latePiece,L,R,A.rewrite _ hx.2,B.rewrite _ hx.2]
    exact (((j x hx.2).1).mul ((A.moves _ neg_one_lt_zero).sub (A.moves _ hx.2))).add
      ((j x hx.2).2.mul ((C.moves x hx.2).sub
        ((B.moves _ neg_one_lt_zero).sub (B.moves _ hx.2))))

theorem local_source (hp : Physical p P) (a c : Bool) (hd : 0<d)
    (hh : Range h d D) (ht : Range t d D) (hi : Range (fun q => mag (i q)) d D) :
    Local p a h (forcing p c h t i) := by
  cases c
  · exact localB p a hd hh ht hi
  exact localC hp a hd hh ht hi

theorem stationary (hp : Physical p P) (ha : p.α≠0) (c : Bool)
    {r t : ℝ} {i : Vec} (hr : 0<r) (ht : 0<t) (hi : 0<mag i) (hs : r<t+mag i) :
    (∀ a, Local p a (fun _ => r) (fun b _ => source p c r t i b)) ∧
    (∀ a, Routed p P a (fun _ => r) (fun _ => r) (fun b _ => source p c r t i b)) := by
  let d := min r (min t (mag i))
  let D := max r (max t (mag i))
  have hd : 0<d := lt_min hr (lt_min ht hi)
  have x : Range (fun _ => r) d D := ⟨fun _ => by simp [d,D],tendsto_const_nhds⟩
  have y : Range (fun _ => t) d D := ⟨fun _ => by simp [d,D],tendsto_const_nhds⟩
  have z : Range (fun _ => mag i) d D := ⟨fun _ => by simp [d,D],tendsto_const_nhds⟩
  exact ⟨fun a => local_source (i:=fun _ => i) hp a c hd x y z,fun a =>
    routing (r:=fun _ => r) (i:=fun _ => i) hp ha a c tendsto_const_nhds rfl hd x y z (fun _ => hs)⟩

end MWZ.ExchangeCharged
