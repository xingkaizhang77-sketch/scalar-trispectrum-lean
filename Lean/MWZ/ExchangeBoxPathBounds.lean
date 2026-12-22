module
public import MWZ.ExchangeBoxMove

/-! Bounds uniform in the hard momenta along any convergent path. We combine the
two signs of the non-derivative leaf before estimating its time integral. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.Window.Late MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.Attach (HB HE HC leftC rightC Shape)
open MWZ.Tilt (Degree)
variable {p : Model} {P : Bool → Wave} {K : Mom} {i j k : ℝ}
variable (hp : Physical p P) (ha : p.α ≠ 0) (sh : Shape K i j k)

variable {Y : ℝ → Mom} (h : Tendsto Y pos0 (𝓝 K))
include hp ha sh h
lemma charged_path_over (z : Option Bool) (a : Bool) : Over (fun t q => chargedF p (Y q) z a t q) := by
  obtain ⟨d,D,Rng⟩ := controls sh h
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨V,_,M,X,_⟩ := degrees R d D
  let c := Degree.const
  refine ⟨_,_,((c 2).mul ((((c 4).mul V).mul X).mul M)).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin,Rng] with q hq H
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) H.link (ht 1) (ht 0)
    (by unfold costV;positivity) (mid_ok l U H.z (ht 1) p)
    (direct_ok l H.lo U H.x H.y (ht 0) p true z) a
  rw [chargedF,charged_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 1).2 q hq)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_two,vCost,hCost,Profile.leftCost]
  exact le_of_eq (by ring)

lemma neutral_path_over (s d a : Bool) : Over (fun t q => neutralF p (Y q) s d a t q) := by
  obtain ⟨l₀,D,Rng⟩ := controls sh h
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨_,V,M,_,X⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((c 2).mul ((((c 4).mul X).mul V).mul M)).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin,Rng] with q hq H
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (H.lo.trans_le H.z.1) (ht 0) (ht 1)
    (by unfold qCost;positivity) (quartic_bound l H.lo U H.x H.y (ht 0) p s)
    (mix_ok l U H.z (ht 1) p true d) a
  rw [neutralF,neutral_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 0).2 q hq)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_two,mCost,hCost,eCost]
  exact le_of_eq (by ring)

lemma path_path_over (d a b : Bool) : Over (fun t q => pathF p (Y q) d a b t q) := by
  obtain ⟨l₀,D,Rng⟩ := controls sh h
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  obtain ⟨V,W,M,_⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((((((c 4).mul V).mul W).mul M).mul V).mul M).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin,Rng] with q hq H
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (H.lo.trans_le H.y.1) (ht 0) (ht 2)
    (by unfold costV;positivity) (mid_ok l U H.x (ht 0) p)
    (mix_ok l U H.y (ht 2) p true d) a
  have m := mid_ok l U H.z (ht 1) p b
  have w := all_hard R.h R.hv l _ H.link _ (ht 0) _ (ht 1) a b
  have u := mul_le_mul y m (norm_nonneg _) ((norm_nonneg _).trans y)
  have f := mul_le_mul u w (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans u)
  rw [pathF,path_eq,norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul f (G L hl _ (ht 1).2 q hq) (norm_nonneg _)
    ((mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans f)).trans
  have drop : r L (t 1)^20 ≤ r L (t 1)^13 :=
    pow_le_pow_of_le_one (rp l (ht 1).2).le (ru l (ht 1)) (by decide)
  let Q := 4*vCost R l₀ D L*mCost R l₀ D L*hCost R L*vCost R l₀ D L*hCost R L*(A*L^2)
  have q₀ : 0≤Q := by unfold Q vCost mCost hCost costV costM; positivity
  have hm := rp l (ht 0).2
  have he := rp l (ht 2).2
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left drop
    (show 0≤Q*r L (t 0)^13*r L (t 2)^13 by positivity)) _)
  · exact le_of_eq (by unfold Q vCost mCost hCost; ring)
  · simp only [majorant,Fin.prod_univ_three]
    exact le_of_eq (by unfold Q; ring)

lemma other_path_over (d a b : Bool) : Over (fun t q => otherF p (Y q) d a b t q) := by
  obtain ⟨l₀,D,Rng⟩ := controls sh h
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨V,W,M,_⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((((((c 4).mul V).mul W).mul M).mul V).mul M).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin,Rng] with q hq H
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (H.lo.trans_le H.y.1) (ht 1) (ht 2)
    (by unfold costV;positivity) (mid_ok l U H.z (ht 1) p)
    (mix_ok l U H.y (ht 2) p true d) b
  have m := mid_ok l U H.x (ht 0) p a
  have w := all_hard R.h R.hv l _ H.moved _ (ht 0) _ (ht 1) a b
  have u := mul_le_mul y m (norm_nonneg _) ((norm_nonneg _).trans y)
  have f := mul_le_mul u w (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans u)
  rw [otherF,other_eq,norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul f (G L hl _ (ht 0).2 q hq) (norm_nonneg _)
    ((mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans f)).trans
  have drop : r L (t 0)^20 ≤ r L (t 0)^13 :=
    pow_le_pow_of_le_one (rp l (ht 0).2).le (ru l (ht 0)) (by decide)
  let Q := 4*vCost R l₀ D L*mCost R l₀ D L*hCost R L*vCost R l₀ D L*hCost R L*(A*L^2)
  have q₀ : 0≤Q := by unfold Q vCost mCost hCost costV costM; positivity
  have hm := rp l (ht 1).2
  have he := rp l (ht 2).2
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left drop
    (show 0≤Q*r L (t 1)^13*r L (t 2)^13 by positivity)) _)
  · exact le_of_eq (by unfold Q vCost mCost hCost; ring)
  · simp only [majorant,Fin.prod_univ_three]
    exact le_of_eq (by unfold Q; ring)

end MWZ.ExchangeBox
