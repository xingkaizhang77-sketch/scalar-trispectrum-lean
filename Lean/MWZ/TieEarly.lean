module
public import MWZ.TieFold
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The equal branch weights of the nonlocal sector use the ordinary sign sum, before the final cutoff is removed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k l : Vec}
  (hl : 0<mag l) (eq : mag k=mag l) (hz : k+l=0) (q i : Bool)
  {δ : ℝ} (hd : 0<δ)

def early (W : Cutoffs) (p : Model) (k l : Vec) (q i : Bool) (d : ℝ) (z : Bool) :=
  ∑ a : Bool, ((∑ x, Rate.moment W d z (Split.direct p k l q x) 0 a (index p.m i)) +
    ((∑ y, Rate.moment W d z (Split.mixed p k l q y) 0 a (index p.m i)) +
      ∑ y, Rate.moment W d z (Split.mixed p l k q y) 0 a (index p.m i)))

lemma early_eq (k l : Vec) (d : ℝ) :
    early W p k l q i d false = Switch.fold W p d k l q i := by
  have a {n : ℕ} (F : Weight n) (j : Fin n) :
      Rate.moment W d false F j = Switch.integral W d F j := rfl
  simp only [early,Switch.fold,Tilt.sumEnd,Bool.not_not,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Fintype.sum_option,a,← Switch.sum_signed,sumAt]
  ac_rfl

def current (b : ℝ) := sumAt (index p.m i) (shifted p hl eq q b)

include hb hz hp in
lemma early_lim :
    Tendsto (fun t : ℝ × ℝ => early (Sector.clip W t.2) p k l q i t.1 true) scan
      (𝓝 (current p hl eq q i W.b)) := by
  have r (a : Bool) := (direct_open (index p.m i) a W hb p hl eq q hz
    (Moving.ne p (Flux.index_sq i p))).add (to_block W hb p hl eq q a hz hp i)
  have c := Common.balanced p l q W (index p.m i)
  change ctAt (index p.m i) true p q l (-W.b) + ctAt (index p.m i) false p q l (-W.b) = 0 at c
  have h := (r true).add (r false)
  simp only [current,sumAt,shifted,directBlock,eq_neg_of_add_eq_zero_left c]
  rw [show ∀ a b c d e : ℂ, a + -e + b + (c+e+d) = a+b+(c+d) by intros;abel]
  simpa only [early,Fintype.sum_bool,OpenEnd.allMix] using h

include hd hl eq in
lemma test_change {n : ℕ} {G : Weight n}
    (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ) :
    Rate.MatchesRate W (fun d X z => early X p k l q i d z * Switch.signed X (d+δ) w G j) := by
  simp only [early,Finset.sum_mul,add_mul]
  apply Rate.sums
  intro a
  apply Rate.MatchesRate.add
  · apply Rate.same
    intro d X
    simp only [Rate.moment,Rate.one]
  apply Rate.MatchesRate.add <;> apply Rate.sums <;> intro y
  · exact Rate.free_change W p hl eq q y a (index p.m i) hg u j w hd
  exact Rate.free_change W p (eq.symm ▸ hl) eq.symm q y a (index p.m i) hg u j w hd


end MWZ.Tie

