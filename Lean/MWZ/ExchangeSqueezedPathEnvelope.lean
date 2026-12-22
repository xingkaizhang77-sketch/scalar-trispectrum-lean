module
public import MWZ.ExchangeSqueezedPathBounds
public import MWZ.ExchangeArmWick
public import MWZ.ExchangeBoxPath

/-! Uniform control up to both time endpoints for every orientation
of a conserving squeezed triangle, allowing both hard moduli to drift. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Late MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeBox MWZ.ExchangeArm
open MWZ.Tilt (Degree)
variable {p : Model} {P : Bool → Wave} {R : ℝ} {i j s : ℝ → Vec}
    (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (c : Moving R i j s)

include hR c in
lemma range : ∀ᶠ k in pos0, Band (R/2) (R+R) (i k) ∧ Band (R/2) (R+R) (j k) :=
  let m := Icc_mem_nhds (half_lt_self hR) (lt_add_of_pos_right R hR)
  (c.scale.eventually m).and (c.swap.scale.eventually m)

include hp ha hR c
lemma derivative_moving (z b : Bool) :
    Over (fun t k => derivative p (i k) (j k) z b t * centered p b (t 0) k) := by
  let m := R/2
  let D := R+R
  have hm : 0<m := half_pos hR
  have hD : 0<D := add_pos hR hR
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  refine ⟨8,_,(Degree.const A).mul (Tilt.arm_degrees R m D).1,?_⟩
  filter_upwards [self_mem_nhdsWithin,range hR c] with k hk q
  obtain ⟨h,w⟩ := q
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l hm hD
  have y := small_charge l hm U h w (ht 0) p z b
  have c := (direct_ok l hm U h w (ht 0) p true (some z)).pos
  rw [derivative_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 0).2 k hk)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_one,Tilt.armA,Profile.leftCost]
  have a := (rp l (ht 0).2).le
  calc
    _ = A * (2*costA p L D (legCost m D R.a R.b L)*L^2)*r L (t 0)^14 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a (ru l (ht 0)) (by decide))
      (by positivity)

lemma mixing_moving (z b : Bool) :
    Over (fun t k => mixing p (i k) (j k) z b t * centered p b (t 0) k) := by
  let m := R/2
  let D := R+R
  have hm : 0<m := half_pos hR
  have hD : 0<D := add_pos hR hR
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  refine ⟨11,_,(Degree.const A).mul (Tilt.arm_degrees R m D).2,?_⟩
  filter_upwards [self_mem_nhdsWithin,range hR c] with k hk q
  obtain ⟨h,w⟩ := q
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l hm hD
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (hm.trans_le w.1) (ht 0) (ht 1)
    (by unfold costV;positivity) (mid_ok l U h (ht 0) p)
    (mix_ok l U w (ht 1) p true z) b
  rw [mixing_eq,norm_mul]
  apply (mul_le_mul y (G L hl _ (ht 0).2 k hk) (norm_nonneg _) ((norm_nonneg _).trans y)).trans
  simp only [majorant,Fin.prod_univ_two,Tilt.armB,Profile.armCost]
  exact le_of_eq (by ring)

end MWZ.ExchangeSqueezed
