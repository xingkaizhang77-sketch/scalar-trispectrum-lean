module
public import MWZ.EvenTail
/-! Weighted sign sums on the union of the two early regions. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late MWZ.Tilt Clock.BD.Schlafli
variable {L x y m H V U k : ℝ} {f g : EndPt}

lemma recover (l : 1 ≤ L) (h : x ∈ Ico (-L) 0) (z : x ≤ -1) :
    1 ≤ L^2*r L x^6 := by
  have lt : 0<L := by linarith
  have j : 1 ≤ -x := by linarith
  rw [r4 lt h.2] at j
  have b := one_le_pow₀ j (n:=2)
  rw [mul_pow,← pow_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (rp lt h.2).le (ru lt h) (by decide)) (by positivity))

lemma far_half (l : 0 < L) (l' : 1≤L) (h : Hard L m H) (hh : 0 ≤ H) (hk : 0 < k)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) (v : 0 ≤ V)
    (j : ∀ a, ‖f a‖ ≤ V*r L x^8) (w : Leaf (r L y) U g) (z : x ≤ -1 ∨ y ≤ -1) :
    ‖∑ a, Window.Late.half m k x y f g a‖ ≤
      4*V*U*H*L^2*(r L x^13*r L y^13) := by
  have u := w.pos
  have px := (rp l hx.2).le
  have py := (rp l hy.2).le
  rcases z with z|z
  · apply (half_bound l h hh hk hx hy v j w).cancel.trans
    apply (le_mul_of_one_le_right (by positivity) (recover l' hx z)).trans
    exact le_of_eq (by ring)
  · have v' : 1 ≤ L^2*r L y^7 := by
      have j : 1 ≤ -y := by linarith
      rw [r4 l hy.2] at j
      have b := one_le_pow₀ j (n:=2)
      rw [mul_pow,← pow_mul] at b
      exact b.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one py (ru l hy) (by decide)) (by positivity))
    have b (a : Bool) :
        ‖Window.Late.half m k x y f g a‖ ≤ V*r L x^8 * (2*(U*(H*r L x^6*r L y^6))) := by
      rw [Window.Late.half,norm_mul]
      apply mul_le_mul (j _) (boolnorm _) (norm_nonneg _) (by positivity)
      intro b
      rw [norm_mul]
      exact mul_le_mul (w.bound b) (h k hk x hx y hy a b) (norm_nonneg _) u
    apply (boolnorm b).trans
    apply (le_mul_of_one_le_right (by positivity) v').trans
    exact le_trans (le_of_eq (by ring :
      2*(V*r L x^8 * (2*(U*(H*r L x^6*r L y^6)))) * (L^2*r L y^7) =
        4*V*U*H*L^2*(r L x^13*r L y^13)*r L x))
        (mul_le_of_le_one_right (by positivity) (ru l hx))

section
variable {p : Model} {d D : ℝ} (P : Profile p) (hd : 0<d) (hD : 0<D)
    {k l : Vec} (hk : Band d D k) (hl : Band d D l)
include hd hD hk hl in
lemma one_far (x : Option Bool) (hL : 1≤L) (t : Times 1) (ht : ∀ u, t u ∈ Ico (-L) 0)
    (z : earlyZone t) :
    ‖∑ s, (Split.direct p k l q x) s t‖ ≤ armA P d D L * Window.Late.majorant L t := by
  have lt : 0<L := by linarith
  have u := all_legs P.ha P.j P.hb P.k lt hd hD
  have b := (direct_ok lt hd u hk hl (ht 0) p q x).endpt (rp lt (ht 0).2).le (ru lt (ht 0))
  have s : (∑ s, (Split.direct p k l q x) s t) =
      2*(∑ a, Window.Late.direct p q x k l (t 0) a) := by
    rw [splitSigns]
    simp only [emptySigns,Split.direct,Fin.cons_zero,Window.Late.direct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  obtain ⟨j,hj⟩ := z
  have ht' : t 0 ≤ -1 := (Subsingleton.elim j 0) ▸ hj
  have v := recover hL (ht 0) ht'
  apply (mul_le_mul_of_nonneg_left b.cancel (by norm_num : (0:ℝ)≤2)).trans
  simp only [armA,Profile.leftCost,Window.Late.majorant,Fin.prod_univ_one]
  have c := b.pos
  have t0 := rp lt (ht 0).2
  apply (le_mul_of_one_le_right (by positivity) v).trans
  exact le_of_eq (by ring)

include hd hD hk hl in
lemma two_far (x : Bool) (hL : 1≤L) (t : Times 2) (ht : ∀ u, t u ∈ Ico (-L) 0)
    (z : earlyZone t) :
    ‖∑ s, (Split.mixed p k l q x) s t‖ ≤ armB P d D L * Window.Late.majorant L t := by
  have lt : 0<L := by linarith
  have u := all_legs P.ha P.j P.hb P.k lt hd hD
  have c := u.pos
  have h := all_hard P.h P.hv lt
  have s : (∑ s, (Split.mixed p k l q x) s t) =
      (∑ a, Window.Late.half p.m (mag l) (t 0) (t 1) (mid p k (t 0)) (Window.Late.mix p q x l (t 1)) a) := by
    rw [split2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Window.Late.half,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ins _ _ a _ * ins _ _ b _ * Window.external _ _ a _ * Window.external _ _ b _ *
        rline _ (t 0) (t 1) a b = _
    unfold mid Window.Late.mix
    ring
  rw [s]
  simp only [armB,Profile.armCost,Window.Late.majorant,Fin.prod_univ_two]
  exact far_half lt hL h (by positivity) (hd.trans_le hl.1) (ht 0) (ht 1)
    (by unfold costV; positivity) (mid_ok lt u hk (ht 0) p) (mix_ok lt u hl (ht 1) p q x)
    (by obtain ⟨k,g⟩ := z;fin_cases k; exact Or.inl g;exact Or.inr g)
end

end MWZ.Even
