module
public import MWZ.RawCut
/-! The fixed-time integral after subtracting only the power of the
direct contact admits both iterated readings and the shared reading. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def arm (j : Vec) (q : Bool) : Block :=
  out p j q - Flux.residue p (mag j) q

def pairedAt (i j : Vec) (b : Bool) :=
  ∑ q : Bool, products p.m (arm p i q) (arm p j (!q)) b

lemma reverse (i j : Vec) :
    pairedAt p i j true = pairedAt p j i false := by
  simp only [pairedAt,reverse_product,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  exact add_comm _ _

lemma evaluate (K : Mom) (hi : 0<mag (K 1)) (hj : 0<mag (K 3)) :
    pairedAt p (K 1) (K 3) false =
    Local.selected p (K 1) (K 3) false - Trace.harmonics p K := by
  have h : Trace.harmonics p K = Flux.total p (K 1) (K 3) := by
    rw [Flux.pair p hi hj]
    simp only [Trace.harmonics,Trace.mode,Flux.exact_phase p hi hj]
  rw [h,pairedAt,Local.selected,Flux.total,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have z (v : ℝ) : sumAt v (-Flux.residue p (mag (K 3)) (!q)) = 0 := by
    simp only [sumAt,Pi.neg_apply,Flux.neg]
    abel
  unfold arm
  rw [sub_eq_add_neg (out p (K 3) _),sum_right _ _ _ _ z,Surface.subtract]

include H in
lemma value (ha : p.α≠0) :
    let K := X 0
    pairedAt p (K 1) (K 3) (flipAt K) =
    printedLocal p (mag (K 1)) (mag (K 3)) - Trace.harmonics p (sortedMom K) := by
  intro K
  rw [← Surface.sorted p H ha,← evaluate p _ (Trace.pos H 1) (Trace.pos H 3)]
  unfold sortedMom
  cases flipAt K
  · rfl
  · exact reverse p _ _

include H in
lemma local_read (hl : 0<p.l) (ha : p.α≠0) :
    let K := X 0
    let z := printedLocal p (mag (K 1)) (mag (K 3)) - Trace.harmonics p (sortedMom K)
    Double (factor p K) z ∧ Joint (factor p K) z := by
  intro K
  dsimp only
  rw [← value p H ha]
  have u := H.lower.trans_le (H.refband 1 (by decide)).1
  have v := H.lower.trans_le (H.refband 3 (by decide)).1
  have x (q : Bool) := finite p u H.pairs.1 H.zero.1 hl q
  have y (q : Bool) := finite p v H.pairs.2 H.zero.2 hl (!q)
  have f (q : Bool) := both_products (x q) (y q) (flipAt K)
  have g (q : Bool) := crossed_joint (x q) (y q) (flipAt K)
  unfold factor
  simp only [pairedAt,Fintype.sum_bool]
  exact ⟨(f true).add (f false),(g true).add (g false)⟩

include H in
theorem four_read (hl : 0<p.l) (ha : p.α≠0) {s : ℝ} (hs : 0<s) :
    let K := X 0
    let z := Moving.paper p (K 1) (K 3) s - Trace.harmonics p (sortedMom K)
    Double (kept p s K) z ∧ Joint (kept p s K) z := by
  intro K
  dsimp only
  rw [Local.sum_paper,add_sub_right_comm]
  have d : Double (diagonal p s K) (printed p s K) :=
    ⟨read_pair p H hs ha,read_reverse p H hs ha⟩
  have e := local_read p H hl ha
  exact ⟨e.1.add d,e.2.add (phase_joint p H hs ha)⟩
end MWZ.Common
