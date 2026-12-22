module
public import MWZ.PhaseLine
/-! An ordered exchange integral with independent endpoint windows.
Each hard mixing insertion shares the window of its own endpoint. -/
open Complex Clock Clock.Bulk MeasureTheory
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} {s : ℝ}
def endpoint (i j : Vec) (q : Bool) (z : Field) : ℂ :=
  let D := fun a x => termAt w (Split.direct p i j q x) ![a] 0 z
  let J := fun i j a y => termAt w (mixed p i j q y) ![a,true] 0 z +
      termAt w (mixed p i j q y) ![a,false] 0 z
  ∑ a : Bool, (D a none + (D a (some false) + D a (some true)) +
    (J i j a true + J i j a false + (J j i a true + J j i a false)))

set_option maxHeartbeats 800000 in
lemma integrate_end (hi : 0<mag i) (hj : 0<mag j) (q : Bool) {z : Field} {c : Bool → ℂ}
    (h : ∀ b t, t<0 → z b t = expansion p.m c t) :
    endpoint w p i j q z = ∑ u : Bool, c u * part p i j q u w := by
  have a (x : Option Bool) (b : Bool) :=
    integrate w _ ![b] 0 (direct_reg w p i j q x _) h
  have b (y : Bool) (a d : Bool) :=
    integrate w _ ![a,d] 0 (mix_reg w p i j hj q y _) h
  have d (y : Bool) (a d : Bool) :=
    integrate w _ ![a,d] 0 (mix_reg w p j i hi q y _) h
  simp only [endpoint,a,b,d,part,sumAt,rawAt,triplet,pairMoment,Fintype.sum_bool]
  ring

def twoEnds (s : ℝ) (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool, endpoint l p (K 0) (K 1) q (fun a x =>
    endpoint r p (K 2) (K 3) (!q) (displacement s p.m a x))

theorem physical_pair (hs : 0<s) (K : Mom) (hk : ∀ i : ℕ, i < 4 → 0 < mag (K i))
    (l r : Cutoffs) :
    twoEnds p s K l r = diagonal p s K l r := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  rw [twoEnds,diagonal,Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  let c := fun u => amplitude s p.m u * part p (K 2) (K 3) (!q) u r
  let z := fun a x => endpoint r p (K 2) (K 3) (!q) (displacement s p.m a x)
  have h (a : Bool) (x : ℝ) (hx : x<0) : z a x = expansion p.m c x := by
    unfold z
    rw [integrate_end r p (hk 2 (by decide)) (hk 3 (by decide)) (!q) (z := displacement s p.m a x) (fun b t ht => shape hs hm a b hx ht)]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [c];ring
  rw [integrate_end l p (hk 0 (by decide)) (hk 1 (by decide)) q h]
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [c,amplitude,paired];ring
end MWZ.Probe
