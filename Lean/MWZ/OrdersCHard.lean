module
public import MWZ.OrdersCMix
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.CPair
open MWZ.Spectrum (pos0)
variable {r m l : ℝ} {F G : Wave}

open Clock.Bulk.SK.PairFlux
variable {V : Vacuum r m}

lemma combine {j k h : Sample (Δ m) (ix l) r r r → ℂ} {x y : ℂ}
    (u : Stable (stripped l V.kernel j) x) (v : Stable (stripped l V.kernel k) y)
    (a b : ℂ) (e : ∀ A, h A = a*j A + b*k A) :
    Stable (stripped l V.kernel h) (a*x+b*y) := by
  apply ((u.scale a).add (v.scale b)).congr
  intro w _
  simp only [stripped,PairFlux.pair,e,Pi.smul_apply,smul_eq_mul]
  ring

theorem groups (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d h : ℂ)
    (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) :
    (∃ A, Stable (fun w => stripped l V.kernel PairFlux.direct w -
      Bulk.quartic d*h*stripped l V.kernel PairFlux.contraction w) A) ∧
    (∃ B, Stable (fun w =>
      let j := stripped l V.kernel (shiftedIntegral d h hh) w;
      -Bulk.cubic d l * (j+j)) B) ∧
    ∃ C, Stable (hardVertex l V d h hh) C := by
  obtain ⟨a,b,c⟩ := contacts l V hm
  have f := combine (h:=PairFlux.contraction) a c (current (Δ m) (ix l) 1) (-1) (fun A => by
    rw [eq_sub_iff_add_eq.mpr (contact_identity A)];unfold current move;ring)
  have g := combine (h:=insertion) a b (move (Δ m) (ix l) 1) 1 (fun A => by
    rw [sub_eq_iff_eq_add.mp (insertion_identity A)];unfold move;ring)
  have i := combine (h:=PairFlux.mixed) a (surfacePair l V hm) (pinch (Δ m) (-I))
    (-(2*Δ m)⁻¹) (fun A => by rw [eq_sub_iff_add_eq.mpr (reduce A)];unfold pinch;ring)
  have j := combine (h:=shiftedIntegral d h hh) i g (1-d) (-I*d*h/2) (fun A => by
    have e := shift_identity d h hh A
    unfold extraMix at e
    linear_combination e)
  have t := a.sub (f.scale (Bulk.quartic d*h))
  have o := (j.add j).scale (-Bulk.cubic d l)
  refine ⟨⟨_,t⟩,⟨_,o⟩,⟨_,(t.add o).congr ?_⟩⟩
  intro w _
  dsimp only [hardVertex]
  ring

open Clock.Paper
theorem hard (j : AppendixC.Diagram) {α y : ℝ} (c l : ℝ)
    (ha : α≠0) (hn : y≠0) (hy : y^2=m^2) :
    ∃ C, Stable (AppendixC.hardPart j α c l m y) C := by
  have k := groups l (BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn) hn
    (↑(1-c:ℝ):ℂ) _ (dictionary α l m y ha hy).2.2.1
  rw [AppendixC.hardPart,dite_eq_left ⟨ha,hn,hy⟩]
  cases j with
  | a => exact k.1
  | b => exact k.2.1
  | total => exact k.2.2
end MWZ.Orders.CPair
