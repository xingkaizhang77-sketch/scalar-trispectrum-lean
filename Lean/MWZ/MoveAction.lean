module
public import MWZ.MoveResult
public import MWZ.CutTest
/-! The finite contraction leaves the ordering correction, a joint vs
separate window comparison and a common terminal subtraction. The angle
correction is now evaluated, rather than counted in this remainder. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window.Late MWZ.Window.Split MWZ.Link
variable (p : Model) (ks : ℝ) (w : Cutoffs) (e r : ℝ)

def samplePairs : Sides := fun i j q => stub w p ks i j q + keep p ks i j q w
def independent : Sides := fun i j q => withAngle p ks i j q e r
def terminal (k : Mom) :=
  inserts (samplePairs p ks w) (stub w p ks) (fun i j q => keep p ks i j q w) k
def joint (k : Mom) :=
  inserts (samplePairs p ks w) (independent p ks e r)
    (samplePairs p ks w - independent p ks e r) k

def rest (X : MWZ.Late.Legs) (n : ℕ) (h : ℝ) :=
  let k := mom X.p X.q X.r X.s
  complementary w p k +
    (timeOrder w p k - Ray.tail p e r (mag X.q) (mag X.s) n h) +
    (if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p ks k else 0) +
    joint p ks w e r k - terminal p ks w k

lemma split_windows (k : Mom) (ij : mag (k 0)=mag (k 1)) (kl : mag (k 2)=mag (k 3)) :
    sew (stub w p ks) k (flipAt k) =
      joinedAngle p ks (k 0) (k 1) (k 2) (k 3) e r + joint p ks w e r k - terminal p ks w k := by
  have x := replace_one (samplePairs p ks w) (stub w p ks) (fun i j q => keep p ks i j q w) k
    (fun _ => rfl) (fun _ => rfl)
  have z := replace_one (samplePairs p ks w) (independent p ks e r)
    (samplePairs p ks w - independent p ks e r) k
    (fun _ => (add_sub_cancel _ _).symm) (fun _ => (add_sub_cancel _ _).symm)
  have f : flipAt k = decide (mag (k 3) < mag (k 1)) := by
    simp [flipAt,ij,kl,show mag (k 3)+mag (k 3) < mag (k 1)+mag (k 1) ↔
      mag (k 3) < mag (k 1) by constructor <;> intro <;> linarith]
  have J : joinedAngle p ks (k 0) (k 1) (k 2) (k 3) e r =
      sew (independent p ks e r) k (flipAt k) := by rw [f];rfl
  rw [J,joint,terminal,← z,x,add_sub_cancel_right]

variable {p ks} {X : MWZ.Late.Legs} {d D : ℝ}
theorem identity (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hd : 0 < d) (band : HardBand d D (mom X.p X.q X.r X.s))
    (equal : equalPairs X) (mass : mag (X.p + X.q) = ks) (hs : 0 < ks) (n : ℕ) (h : ℝ) :
    contracted4 w p p.BG X =
      clock p ks X.p X.q X.r X.s n h e r + rest p ks w e r X n h +
        residual p (mom X.p X.q X.r X.s) ks w := by
  obtain ⟨_,f,v,A,_,_,_⟩ := certificate p g pot hg
  have eq := ((Action.settles A.1 p.scale_pos p.principal A.2.1).2.2.2 A.2.2).1
  have a : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have c := contraction A w X
  rw [a] at c
  have z : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  have y := ninety_eight w p hs hd band z mass
  have xx := split_windows p ks w e r (mom X.p X.q X.r X.s) equal.1 equal.2
  rw [← c,← difference_full A]
  simp only [replaced,y,collect_all,xx,rest,complementary,clock,mom]
  abel

theorem compare (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (n : ℕ) (ha : p.α ≠ 0) {d D ks : ℝ} (hd : 0 < d)
    (X : MWZ.Late.Legs) (band : HardBand d D (mom X.p X.q X.r X.s))
    (equal : equalPairs X) (mass : mag (X.p+X.q) = ks) (hs : 0 < ks) :
    let C := clock p ks X.p X.q X.r X.s n
    (∀ (w : Cutoffs) (e r h : ℝ), contracted4 w p p.BG X =
      C h e r + rest p ks w e r X n h + residual p (mom X.p X.q X.r X.s) ks w) ∧
    Ordered.EvaluatesOrdered C
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag X.q) (mag X.q) (mag X.s) (mag X.s) ks +
        angular p (mag X.q) (mag X.s) ks) ∧
    small (angular p (mag X.q) (mag X.s)) := by
  have z : X.r+X.s = -(X.p+X.q) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← add_assoc]
    exact X.conservation
  have right : mag (X.r+X.s) = ks := by
    have neg (j : Vec) : mag (-j) = mag j := by simp [mag,scalar]
    rw [z,neg,mass]
  exact ⟨fun w e r h => identity w e r g pot hg hd band equal mass hs n h,
    from_pairs p (hd.trans_le (band 1 (by decide)).1)
      (hd.trans_le (band 3 (by decide)).1) equal.1 equal.2 hs mass right ha n,
    quadratic p _ _⟩
end MWZ.Moving
