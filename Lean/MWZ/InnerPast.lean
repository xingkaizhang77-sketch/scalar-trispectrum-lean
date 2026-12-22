module
public import MWZ.InnerTail
/-! All seven cubic terms with fixed early endpoint. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late MWZ.Tilt
variable {G : Weight n} (m : ℝ)

theorem trunk_limit (ha : a<0) (he : 0<e) (he' : e≤1) (r : Fin n)
    (hf : ∀ w, acceptable w G) (hg : ∀ u, Uniform (G u))
    {d : ℕ} {C : ℝ → ℝ} (c : Degree d C)
    (v : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ u, t u ∈ Ico (-L) 0) →
      earlyZone t → ‖∑ s, G s t‖ ≤ C L * Window.Late.majorant L t) :
    finishes (fun x : ℝ × ℝ => (against (R a x) (Tilt.tilt e G) r (Mean.plain p q m) -
      Tilt.first (W a x.2) p q m e G r)/(x.1:ℂ)^(3/2:ℂ)) := by
  obtain ⟨A,b,h⟩ := degree_bound ((c.mul (Degree.const (magnitude p q m))).mul (Degree.var.pow 2))
  have g (b : ℝ) (hb : b<0) : Integrable (trunk p q m e G r) (Window.base (Span.past b) n) :=
    integrable_finsetSum _ (fun u _ => past_ok (restrictTo a b ha hb) p q m he r hf hg u)
  have z (t : Times n) (ht : Tilt.neg t) (j : earlyZone t) :
      ‖trunk p q m e G r t‖ * rad t ^ 2 ≤ A/e^(d+0+1*2) * ‖Tilt.env t‖ := by
    have w (i : Fin n) : t i ∈ Ico (-rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
    have u : 0 ≤ Window.Late.majorant (rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    have m0 : 0 ≤ magnitude p q m := norm_nonneg _
    rw [trunk_norm p q m r ht]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (v _ (big t) t w j) (norm_nonneg _)) m0) (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul (h e he he' n t) ((cap_bound t ht).trans (le_abs_self _)) u (by positivity))
    exact le_of_eq (by ring)
  apply (early_gap ha g (by positivity) z).congr
  filter_upwards [start] with x hx
  have b' (s : Signs n) : Integrable
      (fun y => Tilt.tilt e G s y * Mean.plain p q m (s r) (y r))
      (Window.base (window (R a x)) n) := by
    rw [← tilt_aux he.le]
    exact plain_int _ p m q r (Tilt.regular he.le (hf _)) s _
  have c' (s : Signs n) : Integrable
      (fun y => Tilt.tilt e G s y * Mean.plain p q m (s r) (y r))
      (Window.base (Span.past x.2) n) :=
    past_ok (restrictTo a x.2 ha hx.2) p q m he r hf hg s
  simp only [trunk,integral_finsetSum _ (fun s _ => b' s),integral_finsetSum _ (fun s _ => c' s)]
  rw [window_eq ha hx.2]
  rfl


section
variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)

include hk hl ha he he' in
lemma initial_tags (m : ℝ) (z : Tag) :
    finishes (fun x : ℝ × ℝ => (cubic (W a x.2) p q k l m e x.1 z -
      Tilt.plain (W a x.2) p q m e k l z)/(x.1:ℂ)^(3/2:ℂ)) := by
  obtain ⟨P⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have b₁ : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees P d D
  rcases z with y|⟨_|_,y⟩
  · exact trunk_limit p q m ha he he' 0 (fun w => direct_reg w p k l (!q) y)
      (direct_growth p hl hk (!q) y) c (fun _ => one_far (!q) P hd hD b₁ b₂ y)
  · exact trunk_limit p q m ha he he' 0 (fun w => mix_reg w p k l hl (!q) y)
      (mixed_growth p hl hk (!q) y) b (fun _ => two_far (!q) P hd hD b₁ b₂ y)
  · exact trunk_limit p q m ha he he' 0 (fun w => mix_reg w p l k hk (!q) y)
      (mixed_growth p hk hl (!q) y) b (fun _ => two_far (!q) P hd hD b₂ b₁ y)

include hk hl eq he he' in
lemma piece_limit (z : Tag) :
    finishes (fun x : ℝ × ℝ =>
      (Even.piece (W a x.2) p q hi hj k l e x.1 z -
       (x.1:ℂ)^3 * Tilt.plain (W a x.2) p q (mag j) e k l z)/(x.1:ℂ)^(9/2:ℂ)
       - Mean.cycle p q x.1 * tag p q hi hj ha k l e z x) := by
  apply (initial_tags p q hk hl ha he he' (mag j) z).congr
  filter_upwards [start,both.eventually (Ioo_mem_nhdsLT ha)] with x hx hx'
  have hw : (W a x.2).a ≤ x.1*(W a x.2).b := by rw [window_eq ha hx.2]; exact hx'.1.le
  rw [Even.piece,dite_eq_left hx.1,adjust hx.1 _ _ (cubic (W a x.2) p q k l (mag j) e x.1 z),
    change_tag _ p q hi hj hk hl eq he hx.1 hw]
  have j' : low (W a x.2) p q hi hj k l e x.1 z = tag p q hi hj ha k l e z x := by
    unfold Even.low Even.tag Even.row Even.val Even.R
    rw [window_eq ha hx.2]
    rfl
  rw [j',add_sub_cancel_left]

end
end MWZ.Inner
