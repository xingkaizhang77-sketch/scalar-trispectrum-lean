module
public import MWZ.OpenShort
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Comparison with the weighted past integral. The additive error bound is uniform over the entire omitted short interval. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open Clock.Bulk.SK
variable {G : Weight 1} (g : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (v : ℝ) (a : Bool)
variable (W : Cutoffs) (hb : -1 ≤ W.b)

def gap (G : Weight 1) (e x : ℝ) := Spectrum.full (raw G 0 v ![a]) e x -
  Spectrum.full (raw G 0 v ![a]) e (-W.b) -
  Join.closing (Spectrum.integral (raw G 0 v ![a])) W.b (-x)

include g u hb in
lemma single_gap :
    ∃ C : ℝ, ∀ e : ℝ, 0<e → ∀ᶠ x in pos0, ‖gap v a W G e x‖ ≤ e^2*C := by
  obtain ⟨C,c⟩ := short u v a
  refine ⟨C,fun e he => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr W.hb)] with x hx
  have hn := neg_lt_zero.mpr hx.1
  let V := restrictTo W.b (-x) W.hb hn
  have r : V.a ≤ V.b := le_neg.mpr hx.2.le
  have h := moment_reg v 0 g ![a]
  have i := Spectrum.integrable h ((u ![a]).mul (Spectrum.power 0 v)) he hx.1
  rw [gap,Join.closing,dite_eq_left (And.intro W.hb hn)]
  have d := divide V _ r i
  have m := c V hb r e he
  rw [integral_sub (on_window h V e) (on_box (h V))] at m
  simp only [Spectrum.full,neg_neg,Spectrum.integral]
  simp only [V,restrictTo] at d m
  rw [d,add_sub_cancel_left]
  exact m

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)

def trio (k l : Vec) (e x : ℝ) :=
  ∑ z : Option Bool, Spectrum.full (raw (Split.direct p k l q z) 0 v ![a]) e x

include hl eq in
lemma three_match :
    Matches (fun w => triplet w p k l q a v) (trio v a p q k l) := by
  have h (z : Option Bool) := single_match 0
    (moment_reg v 0 (fun w => direct_reg w p k l q z) ![a])
    ((direct_growth p hl (eq.symm ▸ hl) q z ![a]).mul (Spectrum.power 0 v))
  unfold trio
  simp only [Fintype.sum_option,Fintype.sum_bool,add_comm
    (Spectrum.full (raw (Split.direct p k l q (some true)) 0 v ![a]) _ _) _]
  exact (h none).add ((h (some false)).add (h (some true)))

include hl eq hb in
lemma three_gap :
    ∃ C : ℝ, ∀ e : ℝ, 0<e → ∀ᶠ x in pos0,
      ‖trio v a p q k l e x - trio v a p q k l e (-W.b) -
      Join.closing (fun w => triplet w p k l q a v) W.b (-x)‖ ≤ e^2*C := by
  have h (z : Option Bool) := single_gap (fun w => direct_reg w p k l q z)
    (direct_growth p hl (eq.symm ▸ hl) q z) v a W hb
  choose C u using h
  refine ⟨∑ z, C z,fun e he => ?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr (fun z => u z e he)] with x hx hs
  rw [Finset.mul_sum]
  have t := (norm_sum_le Finset.univ (fun z => gap v a W (Split.direct p k l q z) e x)).trans
    (Finset.sum_le_sum fun z _ => hs z)
  have hn := neg_lt_zero.mpr (mem_Ioi.mp hx)
  convert t using 2
  simp only [trio,gap,Join.closing,dite_eq_left (And.intro W.hb hn),Fintype.sum_option,Fintype.sum_bool,triplet]
  unfold Split.moment Spectrum.integral raw
  abel
end MWZ.OpenEnd
