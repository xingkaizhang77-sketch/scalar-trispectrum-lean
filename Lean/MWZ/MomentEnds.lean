module
public import MWZ.MomentLoss
/-! Direct test of the nonlocal oscillations with both real switches absent from the start. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure.Far
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.OpenEnd MWZ.Tie
variable (W : Cutoffs) (hb : -1≤W.b) (p : Model) (hp : 0<p.l)
    {k l : Vec} (hl : 0<mag l) (eq : mag k=mag l) (hz : k+l=0)
    (q y a : Bool) (v : ℝ) {d : ℝ} (hd : 0<d)

include hl eq in
lemma mixed :
    Rate.MatchesRate W (fun d X z => Rate.moment X d z (Split.mixed p k l q y) 0 a v) := by
  let g (d : ℝ) (z : Bool) := Rate.sliced (Rate.source p q y a v d z k l) W.b false 0
  refine ⟨fun d => g d false - g d true,?_,?_⟩
  · apply squeeze_zero_norm' _ (Rate.amount_limit p hl eq q y a v one_pos)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    have u (z : Bool) := Rate.source_int p hl eq q y a v e z he.1 he.2.le
    have b := Rate.bound p hl eq q y a v one_pos he.1 he.2.le W.b 0 false
    rw [← Rate.source_diff] at b
    simp only [Pi.sub_apply,Rate.weight,Bool.false_eq_true,ite_false,mul_zero,neg_zero,Real.exp_zero,one_mul,
      integral_sub (u false).integrableOn (u true).integrableOn] at b
    exact b
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  have u (z : Bool) := Rate.inner_limit W (Rate.source_int p hl eq q y a v e z he.1 he.2.le) false 0
  simp only [Rate.selected _ p hl q y a v e _ k]
  exact (u false).sub (u true)

include hl eq in
lemma signs (i : Bool) :
    Rate.MatchesRate W (fun d X z => early X p k l q i d z) := by
  unfold Tie.early
  apply Rate.sums
  intro b
  apply Rate.MatchesRate.add
  · apply Rate.same
    intro d X
    simp only [Rate.moment,Rate.one]
  apply Rate.MatchesRate.add <;> apply Rate.sums <;> intro m
  · exact mixed W p hl eq q m b _
  exact mixed W p (eq.symm ▸ hl) eq.symm q m b _

variable {n : ℕ} {G : Weight n} (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a))
include hd hg u in
lemma end_one (j : Fin n) :
    Tendsto (fun x => Switch.signed (Sector.clip W x) d v G j)
      atBot (𝓝 (OpenEnd.right W.b d v G j)) := by
  unfold Switch.signed OpenEnd.right
  apply tendsto_finsetSum
  intro a _
  simp only [Split.moment,OpenEnd.final,mul_one]
  exact exhaust W (Rate.outer_int hg u j v a W.hb hd)

include hl eq hd in
lemma end_sum (i : Bool) :
    Tendsto (fun x => Switch.fold (Sector.clip W x) p d k l q i)
      atBot (𝓝 (latter p q i W.b d k l)) := by
  have hi : 0<mag k := eq.symm ▸ hl
  unfold Switch.fold latter
  apply tendsto_finsetSum
  intro z _
  rcases z with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Bool.not_not]
  · exact end_one W _ hd (fun X => direct_reg X p _ _ _ _) (direct_growth p hl hi _ _) 0
  · exact end_one W _ hd (fun X => mix_reg X p _ _ hl _ _) (mixed_growth p hl hi _ _) 0
  exact end_one W _ hd (fun X => mix_reg X p _ _ hi _ _) (mixed_growth p hi hl _ _) 0


lemma iterated {f : ℝ → ℝ → ℂ} {a : ℂ} {g : ℝ → ℂ}
    (j : Tendsto (fun t : ℝ × ℝ => f t.1 t.2) scan (𝓝 a))
    (u : ∀ᶠ d in pos0, Tendsto (f d) atBot (𝓝 (g d))) :
    Tendsto g pos0 (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have b := Metric.tendsto_nhds.mp j (ε/2) (by positivity)
  rw [scan,eventually_curry_iff] at b
  filter_upwards [b,u] with d hd hu
  exact lt_of_le_of_lt (le_of_tendsto (hu.dist tendsto_const_nhds) (hd.mono fun _ h => h.le))
    (half_lt_self hε)

include hl eq hz hp hb in
lemma release (i : Bool) :
    Tendsto (fun d => latter p q i W.b d k l) pos0 (𝓝 (Tie.current p hl eq q i W.b)) := by
  obtain ⟨g,t,b⟩ := signs W p hl eq q i
  have v := Tie.early_lim W hb p hp hl eq hz q i
  have u : Tendsto (fun d => latter p q i W.b d k l - g d) pos0
      (𝓝 (Tie.current p hl eq q i W.b)) := by
    apply iterated (f:=fun d x => Tie.early (Sector.clip W x) p k l q i d true) v
    filter_upwards [self_mem_nhdsWithin,b] with d hd he
    have r := (end_sum W p hl eq q (mem_Ioi.mp hd) i).sub he
    simpa only [Tie.early_eq,sub_sub_cancel] using r
  simpa only [sub_add_cancel,add_zero] using u.add t


variable {θ K R s : ℝ} (ht : Allowed θ θ) (hk : 0<K) (kr : K<R) (hs : 0<s)
include hp ht hk kr hs
include hb in
theorem fixed :
    let L := Tie.quad hk (hk.trans kr)
    result W θ p K R s 0 true =
    ∑ i : Bool, ∑ q : Bool, (amp s p.m true i * amp s p.m false i) *
      (Tie.current p L.1 L.2.1 q i W.b *
       Tie.current p L.2.2.2.2.1 L.2.2.2.2.2.1 (!q) i W.b) := by
  have := Tie.well
  obtain ⟨a,b,c,_,f,g,j,_,_⟩ := Tie.quad hk (hk.trans kr)
  have z := (Pure.no_switch W hb ht p hp hk kr hs true).2
  have l := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun q _ =>
    ((release W hb p hp f g j (!q) i).const_mul (Tie.current p a b q i W.b)).const_mul
      (amp s p.m true i * amp s p.m false i)
  apply tendsto_nhds_unique z
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have v := Tie.joint W hb p hp hk kr hs (mem_Ioi.mp hd)
  rw [nhds_prod_eq] at v
  rw [recovers W hb ht p hp hk kr hs (mem_Ioi.mp hd),v.snd.limUnder_eq]
  rfl

theorem late (ha : p.α≠0) :
    Tendsto (fun x => result (frame (-1) x) θ p K R s 0 true) pos0
      (𝓝 (a24 p.α p.Λ p.c p.l p.m K R s : ℂ)) := by
  obtain ⟨a,b,c,_,f,g,j,l,r⟩ := Tie.quad hk (hk.trans kr)
  let X := Geometry.quad K R 0
  have m := Moving.both p (X 1) (X 3) a f ha hs
  dsimp only [X] at m
  rw [l,r] at m
  rw [← m]
  have t := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun q _ =>
    ((Tie.current_limit p hp a b c q i).mul
      (Tie.current_limit p hp f g j (!q) i)).const_mul
        (amp s p.m true i * amp s p.m false i)
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have h : -1 ≤ (frame (-1) x).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx.1⟩)]
    exact neg_le_neg hx.2.le
  exact (fixed _ h p hp ht hk kr hs).symm

end MWZ.Pure.Far

/-! Isolate the ordered remainder after restoring the final-surface term to the weighted product. -/
namespace MWZ.Pure.Near
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.OpenEnd MWZ.Tie
variable (W : Cutoffs) (hb : -1≤W.b) (p : Model) (hp : 0<p.l)
  {θ k r s : ℝ} (ht : Allowed θ θ) (hk : 0<k) (kr : k<r) (hs : 0<s)

def factors (b : ℝ) :=
  let t := Tie.quad hk (hk.trans kr)
  ∑ q : Bool, ∑ i : Bool, Join.packet p i (shifted p t.1 t.2.1 q b) *
    Tie.current p t.2.2.2.2.1 t.2.2.2.2.2.1 (!q) (!i) b

def orderedAt (K : Mom) (a : 0<mag (K 1)) (m : mag (K 0)=mag (K 1)) (b d : ℝ) :=
  (∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => ∑ x : Option Bool, orderedDirect p b d (Split.direct p (K 0) (K 1) q x) G j) z) +
  (∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => pairEnd p a m q b d G j) z) -
  ∑ q : Bool, ∑ i : Bool, Tie.upper p q (K 1) b i * latter p (!q) (!i) b d (K 2) (K 3)

def orderedRest (b d : ℝ) :=
  let t := Tie.quad hk (hk.trans kr)
  orderedAt p (Geometry.quad k r 0) t.1 t.2.1 b d

include hb hp ht hk kr hs in
theorem fixed :
    Tendsto (orderedRest p hk kr W.b) pos0
      (𝓝 (Pure.result W θ p k r s 0 false - factors p hk kr W.b)) := by
  obtain ⟨a,b,c,_,f,g,j,_,_⟩ := Tie.quad hk (hk.trans kr)
  have := Tie.well
  have z := (Pure.no_switch W hb ht p hp hk kr hs false).2
  have l := tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    (Far.release W hb p hp f g j (!q) (!i)).const_mul (Join.packet p i (shifted p a b q W.b))
  apply (z.sub l).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have v := Tie.joint W hb p hp hk kr hs (mem_Ioi.mp hd)
  rw [nhds_prod_eq] at v
  rw [recovers W hb ht p hp hk kr hs (mem_Ioi.mp hd),v.fst.limUnder_eq]
  simp only [OpenEnd.value,OpenEnd.result,directLimit,mixedLimit,orderedRest,orderedAt,
    Tie.packet W p a b,add_mul,Finset.sum_add_distrib]
  abel

include hp hk kr in
theorem product (ha : p.α≠0) :
    Tendsto (fun x => factors p hk kr (frame (-1) x).b) pos0
      (𝓝 (Local.printedLocal p k r - Trace.harmonics p (Geometry.quad k r 0))) := by
  let K := Geometry.quad k r 0
  obtain ⟨a,b,c,_,f,g,j,u,v⟩ := Tie.quad hk (hk.trans kr)
  have e := Local.identify p (K 1) (K 3) a f ha
  rw [decide_eq_false (not_lt.mpr (u.trans_lt (kr.trans_eq v.symm)).le),u,v] at e
  have G := Common.evaluate p K a f
  change Local.selected p (K 1) (K 3) false = _ at e
  rw [← e,← G]
  simp only [Common.pairedAt,Join.products]
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro i _
  have A := (Tie.packet_future p a b q c hp i).comp (Mean.towards (by norm_num : (-1:ℝ)<0))
  have B := Tie.current_limit p hp f g j (!q) (!i)
  have N (y : ℝ) : sumAt y (Common.arm p (K 3) (!q)) = sumAt y (out p (K 3) (!q)) := by
    simp only [sumAt,Common.arm,Pi.sub_apply,Flux.neg]
    abel
  rw [N]
  apply (A.mul B).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx⟩)]
  simp only [Function.comp_apply,mul_neg_one]
  rfl


/-- The explicit remainder is exactly the two ordered terms used in the ratio expansion. -/
theorem scaled {u h δ : ℝ} (hu : 0<u) (hh : 0<h) (hδ : 0<δ) (ku : k<u/h) :
    let t := Tie.quad hk hu
    let K := Geometry.quad k u 0
    orderedRest p hk ku (h*W.b) (δ/h) =
      Tie.error W p K t.1 t.2.1 δ h + (h:ℂ)^3 * Tilt.leading p K W δ := by
  intro t K
  have X (q : Bool) := Tie.ordered W hδ p t.1 t.2.1 q t.2.2.2.1 t.2.2.2.2.1 hh
  obtain ⟨_,_,g⟩ := Common.physical hk hu hh ku.le
  rw [Common.sorted_quad hk (div_pos hu hh) ku.le] at g
  have changeK : Geometry.quad k (u/h) 0 = Span.change K h := g
  have translate : orderedRest p hk ku (h*W.b) (δ/h) =
      orderedAt p (Span.change K h) t.1 t.2.1 (h*W.b) (δ/h) := by
    unfold orderedRest
    congr 1
  rw [translate]
  unfold orderedAt Tie.error Tilt.leading
  rw [sub_eq_iff_eq_add,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact X q

open Clock.Paper
include hp ht hk kr hs in
theorem balance (ha : p.α≠0) :
    Tendsto (fun x => let X := frame (-1) x
      Pure.result X θ p k r s 0 false + Pure.result X θ p k r s 0 true -
        limUnder pos0 (orderedRest p hk kr X.b)) pos0
      (𝓝 ((TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s : ℂ) -
        Trace.harmonics p (Geometry.quad k r 0))) := by
  have t := (product p hp hk kr ha).add (Far.late p hp ht hk kr hs ha)
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := Tie.quad hk (hk.trans kr)
  have Y := Local.sum_paper p (Geometry.quad k r 0 1) (Geometry.quad k r 0 3) s
  rw [Moving.paper,u,v] at Y
  rw [Y,add_sub_right_comm]
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have h : -1 ≤ (frame (-1) x).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx.1⟩)]
    exact neg_le_neg hx.2.le
  dsimp only
  rw [(fixed _ h p hp ht hk kr hs).limUnder_eq,add_sub_right_comm,sub_sub_cancel]

end MWZ.Pure.Near

