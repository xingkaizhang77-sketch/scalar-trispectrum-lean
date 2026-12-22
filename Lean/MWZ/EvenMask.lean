module
public import MWZ.EvenCommon
/-! Absolute bounds with the later attachment sign held fixed. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open Clock.BD.Schlafli QFT.InIn MWZ.Window.Late
def mask (G : Weight n) (r : Fin n) (u : Bool) : Weight n :=
  fun s y => if s r = u then G s y else 0
lemma mask_reg {G : Weight n} (r : Fin n) (h : acceptable w G) :
    acceptable w (mask G r u) := by
  intro s
  unfold mask
  by_cases b : s r = u
  · simp only [b,↓reduceIte]; exact h s
  · simp only [b,↓reduceIte]
    exact continuousOn_const

variable {L d D C : ℝ} {k : Vec}
def keep (b : Bool) (f : EndPt) : EndPt := fun a => if a=b then f a else 0

lemma gated (l : 0<L) (hd : 0<d) (v : Window.Late.Legs L d D C)
    (h : Band d D k) (leg : Band d D j) (ht : t ∈ Ico (-L) 0) (e : Bool) :
    Leaf (r L t) (costA p L D C) (keep u (Window.Late.direct p q (some e) k j t)) := by
    have hc := v.pos

    unfold costA
    apply Leaf.mono _ (le_add_of_nonneg_left (by positivity))
    apply small (by positivity) (rp l ht.2).le (ru l ht)
    intro b
    unfold keep
    split
    case isFalse => rw [norm_zero]; positivity
    have g : ‖if e then (scalar k j:ℂ) else 1‖ ≤ D^2+1 := by
      cases e
      · simp [sq_nonneg]
      · simp only [↓reduceIte,norm_real,Real.norm_eq_abs]
        exact (dotSize hd h leg).trans (le_add_of_nonneg_right zero_le_one)
    unfold Window.Late.direct
    rw [norm_mul,signedNorm,Window.factor,norm_mul,phase_size,Window.fac,norm_mul,norm_neg,norm_pow,norm_real,
      Real.norm_eq_abs,abs_of_neg ht.2,r4 l ht.2,norm_mul]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g (by positivity)) (norm_nonneg _))
      (mul_le_mul (v.size _ h _ ht _ b) (v.size _ leg _ ht _ b) (norm_nonneg _) hc)
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)


open MWZ.Tilt
section
variable {p : Model} (P : Profile p) (hd : 0<d) (hD : 0<D) {k l : Vec}
  (hk : Band d D k) (hl : Band d D l)
include hd hD hk hl in
lemma single (x : Bool) (hL : 1≤L) (t : Times 1) (ht : ∀ u, t u ∈ Ico (-L) 0) :
    ‖signedEnd 0 (mask (Split.direct p k l q (some x)) 0 u) 0 t‖ ≤ armA P d D L * Window.Late.majorant L t := by
  have lt : 0<L := by linarith
  have legs := all_legs P.ha P.j P.hb P.k lt hd hD
  have b := (gated p q u lt hd legs hk hl (ht 0) x).endpt (rp lt (ht 0).2).le (ru lt (ht 0))
  have s : signedEnd 0 (mask (Split.direct p k l q (some x)) 0 u) 0 t =
      2*(∑ a, keep u (Window.Late.direct p q (some x) k l (t 0)) a)*Bulk.power (Δ 0) (t 0) := by
    unfold signedEnd
    rw [splitSigns]
    simp only [emptySigns,mask,keep,Split.direct,Fin.cons_zero,Window.Late.direct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by split <;> ring
  rw [s,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b.cancel (by norm_num))
    (power_norm 0 hL (ht 0).2) (norm_nonneg _) (by have := b.pos; have := rp lt (ht 0).2;positivity)).trans
  simp only [armA,Profile.leftCost,Window.Late.majorant,Fin.prod_univ_one]
  exact le_of_eq (by ring)

include hd hD hk hl in
lemma double (x : Bool) (hL : 1≤L) (t : Times 2) (ht : ∀ u, t u ∈ Ico (-L) 0) :
    ‖signedEnd 0 (mask (Split.mixed p k l q x) 0 u) 0 t‖ ≤ armB P d D L * Window.Late.majorant L t := by
  have lt : 0<L := by linarith
  have legs := all_legs P.ha P.j P.hb P.k lt hd hD
  have c := legs.pos
  have h := all_hard P.h P.hv lt
  have b := half_bound lt h (by positivity) (hd.trans_le hl.1) (ht 0) (ht 1)
    (by unfold costV;positivity) (V:=costV p L (legCost d D P.a P.b L)) (f:=keep u (mid p k (t 0)))
    (fun a => by unfold keep; split; exact mid_ok lt legs hk (ht 0) p a; rw [norm_zero]; unfold costV; positivity) (mix_ok lt legs hl (ht 1) p q x)
  have s : signedEnd 0 (mask (Split.mixed p k l q x) 0 u) 0 t =
      (∑ a, Window.Late.half p.m (mag l) (t 0) (t 1) (keep u (mid p k (t 0))) (Window.Late.mix p q x l (t 1)) a) *
        Bulk.power (Δ 0) (t 0) := by
    unfold signedEnd
    rw [split2,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Window.Late.half,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if a=u then ins _ _ a _ * ins _ _ b _ * Window.external _ _ a _ * Window.external _ _ b _ *
        rline _ (t 0) (t 1) a b else 0) * _ = _
    unfold keep
    unfold mid Window.Late.mix
    split <;> ring
  rw [s,norm_mul]
  apply (mul_le_mul b.cancel (power_norm 0 hL (ht 0).2) (norm_nonneg _)
    ((norm_nonneg _).trans b.cancel)).trans
  simp only [armB,Profile.armCost,Window.Late.majorant,Fin.prod_univ_two]
  exact le_of_eq (by ring)
end

end MWZ.Even
