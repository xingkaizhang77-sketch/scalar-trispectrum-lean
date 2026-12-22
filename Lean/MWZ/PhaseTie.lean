module
public import MWZ.PhaseSample
/-! The extra term at equality of hard energies can contribute to the
soft-independent part only. Keep both orders when taking the contrast. -/
open Complex Filter Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving
variable (w : Cutoffs) (p : Model) {s : ℝ} {i j : Vec}

def rest4 (i j : Vec) (q : Bool) : Block := fun a v =>
  pairMoment w p i j q true a v + pairMoment w p i j q false a v +
  (pairMoment w p j i q true a v + pairMoment w p j i q false a v)

lemma direct_only (i j : Vec) (q : Bool) (hs : 0<s) :
    D3 w p s i j q = weighted s p.m (triplet w p i j q) := by
  funext b a
  have d (x : Option Bool) : D w p s i j q x b a =
      ∑ u : Bool, amp s p.m b u * Split.moment w (Split.direct p i j q x) 0 (FiniteCollapsed.index p.m u) ![a] := by
    rw [← half_split w _ _ (direct_reg w p i j q x ![a]) hs]
    simp only [Split.D,pack,Late.splitSigns,Late.emptySigns,Fin.cons_zero]
    exact Fintype.sum_ite_eq' a _
  simp only [D3,d,weighted,triplet,Pi.add_apply,Fintype.sum_bool]
  ring

lemma mixed_only (hi : 0<mag i) (hj : 0<mag j) (q : Bool) (hs : 0<s) :
    H4 w p s i j q = weighted s p.m (rest4 w p i j q) := by
  have h := actual w p hi hj q hs
  rw [stub,direct_only w p i j q hs] at h
  refine add_left_cancel (h.trans ?_)
  funext b a
  simp only [weighted,rest4,rawAt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma rearrange {a b c d : ℂ} (h : a-c=b-d) : a-b=c-d := by linear_combination h

variable {k : Mom}
theorem tie_same (hs : 0<s) (h : ∀ i : ℕ, i < 4 → 0 < mag (k i)) :
    tie w p s k = tie w p (shift p.m s) k := by
  apply Finset.sum_congr rfl
  intro q _
  rw [direct_only w p _ _ _ hs,direct_only w p _ _ _ (shift_pos _ hs),
    mixed_only w p (h 0 (by decide)) (h 1 (by decide)) _ hs,
    mixed_only w p (h 0 (by decide)) (h 1 (by decide)) _ (shift_pos _ hs)]
  have hm : 0 < p.m := Action.mu_pos p.principal
  have e (b : Bool) := difference hm hs b (triplet w p (k 2) (k 3) q)
    (rest4 w p (k 0) (k 1) (!q))
  apply rearrange
  exact (e false).trans (e true).symm

def adjust (i j : Vec) (q : Bool) : Block :=
  fun a v => rawAt w p i j q a v + (localCT p j q a v w - common p i j q a v w)

lemma opposite (i j : Vec) (q : Bool) (v : ℝ) :
    sumAt v (adjust w p i j q) = sumAt v (rawAt w p i j q) := by
  simp only [adjust,sumAt,localCT,common,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma sample (hi : 0<mag i) (hj : 0<mag j) (q : Bool) (hs : 0<s) :
    samplePairs p s w i j q = weighted s p.m (adjust w p i j q) := by
  rw [samplePairs,actual w p hi hj q hs]
  funext b a
  simp only [keep,weighted,Pi.add_apply,adjust,mul_add,Finset.sum_add_distrib]

lemma invariant (hs : 0<s) (h : ∀ i : ℕ, i < 4 → 0 < mag (k i)) :
    terminal p s w k = terminal p (shift p.m s) w k := by
  have z (t : ℝ) : terminal p t w k =
      sew (samplePairs p t w) k (flipAt k) - sew (stub w p t) k (flipAt k) := by
    rw [MWZ.Link.replace_one (samplePairs p t w) (stub w p t) (fun i j q => keep p t i j q w) k
      (fun _ => rfl) (fun _ => rfl),add_sub_cancel_left]
    rfl
  rw [z,z]
  apply rearrange
  unfold sew
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hm : 0 < p.m := Action.mu_pos p.principal
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  have ht := shift_pos p.m hs
  rw [sample w p a b q hs,sample w p c d (!q) hs,sample w p a b q ht,sample w p c d (!q) ht,
    actual w p a b q hs,actual w p c d (!q) hs,actual w p a b q ht,actual w p c d (!q) ht,
    difference hm hs,difference hm hs]
  simp only [joinedAt,opposite]
end MWZ.Probe
