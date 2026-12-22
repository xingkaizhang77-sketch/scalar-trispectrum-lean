module
public import MWZ.ExchangeBoxEnvelope

/-! Hard branches of the external four-point function. We combine the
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

def chargedF (p : Model) (K : Mom) (z : Option Bool) (a : Bool) (t : Times 2) (q : ℝ) :=
  (∑ b : Bool, HB p K true z ![b,a] t) * centered p a (t 1) q

def neutralF (p : Model) (K : Mom) (s d a : Bool) (t : Times 2) (q : ℝ) :=
  (∑ b : Bool, HE p K true s d ![a,b] t) * centered p a (t 0) q

def pathF (p : Model) (K : Mom) (d a b : Bool) (t : Times 3) (q : ℝ) :=
  (∑ c : Bool, leftC p K true d ![a,b,c] t) * centered p b (t 1) q

def otherF (p : Model) (K : Mom) (d a b : Bool) (t : Times 3) (q : ℝ) :=
  (∑ c : Bool, rightC p (Attach.route K q) true d ![a,b,c] t) * centered p a (t 0) q

lemma charged_eq (p : Model) (K : Mom) (z : Option Bool) (a : Bool) (t : Times 2) :
    (∑ b : Bool, HB p K true z ![b,a] t) =
      2*Window.Late.half p.m (mag (K 0+K 1)) (t 1) (t 0) (mid p (K 2) (t 1))
        (Window.Late.direct p true z (K 0) (K 1) (t 0)) a := by
  simp only [Window.Late.half,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [HB,Split.direct,mid,Window.Late.direct,prop,Dline,rline]
  rw [Dyson.swap_line _ (t 1) (t 0) a b]
  ring

lemma neutral_eq (p : Model) (K : Mom) (s d a : Bool) (t : Times 2) :
    (∑ b : Bool, HE p K true s d ![a,b] t) =
      2*Window.Late.half p.m (mag (K 2)) (t 0) (t 1) (quartic p s (K 0) (K 1) (t 0))
        (Window.Late.mix p true d (K 2) (t 1)) a := by
  simp only [Window.Late.half,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [HE,quartic,Window.Late.mix,prop,Dline,rline]
  ring

lemma path_eq (p : Model) (K : Mom) (d a b : Bool) (t : Times 3) :
    (∑ c : Bool, leftC p K true d ![a,b,c] t) =
      Window.Late.half p.m (mag (K 1)) (t 0) (t 2) (mid p (K 0) (t 0))
        (Window.Late.mix p true d (K 1) (t 2)) a * mid p (K 2) (t 1) b *
      rline (mode (mag (K 0+K 1)) p.m) (t 0) (t 1) a b := by
  simp only [Window.Late.half,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [leftC,HC,mid,Window.Late.mix,prop,Dline,rline]
  ring

lemma other_eq (p : Model) (K : Mom) (d a b : Bool) (t : Times 3) (q : ℝ) :
    (∑ c : Bool, rightC p (Attach.route K q) true d ![a,b,c] t) =
      Window.Late.half p.m (mag (K 1)) (t 1) (t 2) (mid p (K 2) (t 1))
        (Window.Late.mix p true d (K 1) (t 2)) b * mid p (K 0) (t 0) a *
      rline (mode (mag (K 0+ray q)) p.m) (t 0) (t 1) a b := by
  simp only [Window.Late.half,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [rightC,HC,mid,Window.Late.mix,prop,Dline,rline,Attach.route]
  ring

include hp ha sh
lemma charged_over (z : Option Bool) (a : Bool) : Over (chargedF p K z a) := by
  obtain ⟨d,D,H⟩ := range3 sh
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨V,_,M,X,_⟩ := degrees R d D
  let c := Degree.const
  refine ⟨_,_,((c 2).mul ((((c 4).mul V).mul X).mul M)).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (pair sh) (ht 1) (ht 0)
    (by unfold costV;positivity) (mid_ok l U H.z (ht 1) p)
    (direct_ok l H.lo U H.x H.y (ht 0) p true z) a
  rw [chargedF,charged_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 1).2 q hq)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_two,vCost,hCost,Profile.leftCost]
  exact le_of_eq (by ring)

lemma neutral_over (s d a : Bool) : Over (neutralF p K s d a) := by
  obtain ⟨l₀,D,H⟩ := range3 sh
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨_,V,M,_,X⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((c 2).mul ((((c 4).mul X).mul V).mul M)).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (hard2 sh) (ht 0) (ht 1)
    (by unfold qCost;positivity) (quartic_bound l H.lo U H.x H.y (ht 0) p s)
    (mix_ok l U H.z (ht 1) p true d) a
  rw [neutralF,neutral_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 0).2 q hq)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_two,mCost,hCost,eCost]
  exact le_of_eq (by ring)

lemma path_over (d a b : Bool) : Over (pathF p K d a b) := by
  obtain ⟨l₀,D,H⟩ := range3 sh
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  obtain ⟨V,W,M,_⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((((((c 4).mul V).mul W).mul M).mul V).mul M).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (hard1 sh) (ht 0) (ht 2)
    (by unfold costV;positivity) (mid_ok l U H.x (ht 0) p)
    (mix_ok l U H.y (ht 2) p true d) a
  have m := mid_ok l U H.z (ht 1) p b
  have w := all_hard R.h R.hv l _ (pair sh) _ (ht 0) _ (ht 1) a b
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

lemma other_over (d a b : Bool) : Over (otherF p K d a b) := by
  obtain ⟨l₀,D,H⟩ := range3 sh
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha a
  obtain ⟨V,W,M,_⟩ := degrees R l₀ D
  let c := Degree.const
  refine ⟨_,_,((((((c 4).mul V).mul W).mul M).mul V).mul M).mul
    ((c A).mul (Degree.var.pow 2)),?_⟩
  filter_upwards [self_mem_nhdsWithin,(Attach.shifted (K 0)).eventually
    (lt_mem_nhds (hard0 sh))] with q hq hpos
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l H.lo H.hi
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) (hard1 sh) (ht 1) (ht 2)
    (by unfold costV;positivity) (mid_ok l U H.z (ht 1) p)
    (mix_ok l U H.y (ht 2) p true d) b
  have m := mid_ok l U H.x (ht 0) p a
  have w := all_hard R.h R.hv l _ hpos _ (ht 0) _ (ht 1) a b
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
