module
public import MWZ.BDOrderAReduced

/-! An add-back expressed exclusively with ordered complex inner segments,
a real closing time, and outer contours. No real-axis integral is used
in this representation. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum MWZ.FiniteCollapsed
set_option maxHeartbeats 900000

def both (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  ordered p i j q a v θ w - ordered p (-j) j q a v θ w

def pureSide (f : Ref) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  General.average2 (f p j q a v θ w) (f p i q a v θ w) +
    (direct p i j q a v θ w -
      General.average2 (direct p (-j) j q a v θ w) (direct p (-i) i q a v θ w)) +
    both p i j q a v θ w + both p j i q a v θ w

def purePair (f : Ref) (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  General.combine p K s (fun q a v => pureSide f p (K 0) (K 1) q a v θ w)
    (fun q a v => pureSide f p (K 2) (K 3) q a v θ w)

variable {i j : Vec} {p : Model} {K : Mom} {s : ℝ} {P : Bool → Wave}
    (hp : External.Physical p P) (ha : p.α ≠ 0)
include hp ha

lemma both_eq (hi : 0<mag i) (hj : 0<mag j) :
    ∀ᶠ θ in pos0, ∀ q a u, both p i j q a (index p.m u) θ =
      moved p i j q a (index p.m u) θ := by
  simp only [eventually_all]
  intro q a u
  filter_upwards [explicit_density hp ha hi hj q a (index p.m u),
    explicit_density hp ha (by rwa [mag_flip] : 0<mag (-j)) hj q a (index p.m u)] with θ h l
  funext w
  simp only [both,ordered,h,l,moved,nested]

theorem pure_eq (cfg : legal K) (f : Ref) :
    ∀ᶠ θ in pos0, purePair f p K s θ = withRef f p K s θ := by
  filter_upwards [both_eq hp ha (cfg 0 (by decide)) (cfg 1 (by decide)),
    both_eq hp ha (cfg 1 (by decide)) (cfg 0 (by decide)),
    both_eq hp ha (cfg 2 (by decide)) (cfg 3 (by decide)),
    both_eq hp ha (cfg 3 (by decide)) (cfg 2 (by decide))] with θ a b c d
  funext w
  simp only [purePair,withRef,General.combine,Split.tensor,Split.weighted,pureSide,sideWith,a,b,c,d]
  

theorem pure_bd (cfg : legal K) (e : Orders.A.Inspection p K s)
    {f : Ref} (h : ∀ n : ℕ, n<4 → solved f p (K n)) :
    BD (purePair f p K s) (General.rect p K s) := by
  filter_upwards [solvePair hp ha cfg e h,pure_eq (s:=s) hp ha cfg f] with θ w d
  simpa only [d] using w

theorem pure_rel (cfg : legal K) {f g : Ref} (h : ∀ n : ℕ, n<4 → linked f g p (K n)) :
    Rel (realWith f p K s) (purePair g p K s) := by
  filter_upwards [relWith (s:=s) hp ha cfg h,pure_eq (s:=s) hp ha cfg g] with θ w d
  simpa only [d] using w

theorem tilted (cfg : legal K) : Rel (realPair p K s) (purePair flat p K s) :=
  pure_rel hp ha cfg (fun n t q a u => flat_rel p (cfg n t) q a (index p.m u))

end MWZ.BDOrderA.Native
