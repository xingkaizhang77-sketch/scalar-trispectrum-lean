module
public import MWZ.MeanRatio
/-! All exterior legs, including the two placements of each mixing.
Only the later window is dilated, so the result is not a uniform
estimate at a common initial surface. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Probe
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)

def remainder (w : Cutoffs) (h : ℝ) :=
  let K := sortedMom (X 0)
  ∑ q : Bool, ∑ z : Tag, moved w p (Trace.pos H 0) (Trace.pos H 1) q w.ha (K 2) (K 3) z h

def leading (p : Model) (K : Mom) (w : Cutoffs) :=
  ∑ q : Bool, ∑ z : Tag, static w p (K 1) (K 2) (K 3) q z

lemma anchor (w : Cutoffs) : remainder p H w 1 = Trace.rest p H w := by
  have u (v : Vec) : up 1 v = v := by funext i;simp [up]
  simp only [remainder,moved,dite_eq_left one_pos,resize,restrictTo,one_mul,
    u,Trace.rest,Trace.other]

lemma scale9_eq {h : ℝ} (hh : 0<h) : scale9 h = (h:ℂ)^(9/2:ℂ) := by
  rw [scale9,← cpow_natCast,← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne')]
  norm_num

lemma magnitudes (i j : Vec) {h : ℝ} (hh : 0 < h) :
    (mag (up h i) + mag (up h j)) = (mag i + mag j) / h := by
  rw [size hh,size hh,add_div]

theorem compact (w : Cutoffs) (hw : w.a ≤ w.b) :
    Tendsto (fun h : ℝ => (remainder p H w h -
      (h:ℂ)^3 * leading p (sortedMom (X 0)) w) / (h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have v (q : Bool) (z : Tag) := ratio w p hw (Trace.pos H 0) (Trace.pos H 1)
    (Trace.pos H 2) (Trace.pos H 3) q w.ha (Trace.aligned H).1.1 z
  have c := tendsto_finsetSum Finset.univ fun q _ =>
    tendsto_finsetSum Finset.univ fun z _ => v q z
  simp only [Finset.sum_const_zero] at c
  apply c.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [remainder,leading,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_div,scale9_eq (mem_Ioi.mp hh)]

theorem check (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0 < p.l)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0 < s) :
    let K := sortedMom (X 0)
    let z : ℂ := TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
      (mag (X 0 3)) (mag (X 0 3)) s
    let v := Trace.harmonics p K
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - split p H t w w) (𝓝[>] 0)
      (𝓝 (remainder p H w 1 + Link.complementary w p (X 0)))) ∧
    Converges (Local.four p s (X 0)) z ∧ Converges (piece p H) v ∧
    Converges (split p H s) (z - v) ∧
    ∀ w : Cutoffs, w.a ≤ w.b → Tendsto (fun h : ℝ =>
       (remainder p H w h - (h:ℂ)^3 * leading p K w) / (h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h,u,k,t⟩ := result p H g pot hg hlam ha hs
  exact ⟨fun w => by rw [anchor];exact h w,u,k,t,compact p H⟩
end MWZ.Mean
