module
public import MWZ.MoveAction
/-! Equal power labels give the nonlocal part. The two propagator
weights agree, so the raw (unsubtracted) SK sum has a separate reading
on both sides. The unequal labels are deliberately not simplified. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

abbrev Block := Bool → ℝ → ℂ
def column (ks m : ℝ) (u : Bool) (X : Block) : Data :=
  fun b a => amp ks m b u * X a (index m u)
def sumAt (v : ℝ) (X : Block) := X true v + X false v
def joinedAt (ks m : ℝ) (u : Bool) (X Y : Block) :=
  (amp ks m true u * amp ks m false u) *
    (sumAt (index m u) X * sumAt (index m u) Y)

lemma equal_labels (ks m : ℝ) (u f : Bool) (X Y : Block) :
    tensor (column ks m u X) (column ks m u Y) f = joinedAt ks m u X Y := by
  cases f <;> simp only [column,tensor,joinedAt,sumAt,Fintype.sum_bool,Bool.not_true,Bool.not_false,
    ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem separate_labels (ks m : ℝ) (f : Bool) (X Y : Block) :
    tensor (weighted ks m X) (weighted ks m Y) f =
      (∑ u : Bool, joinedAt ks m u X Y) +
      ∑ u : Bool, tensor (column ks m u X) (column ks m (!u) Y) f := by
  have d (A : Block) : weighted ks m A = column ks m true A + column ks m false A := by
    funext b a
    simp only [weighted,column,Pi.add_apply,Fintype.sum_bool]
  rw [d,d,tensor_add,add_tensor,add_tensor,equal_labels,equal_labels]
  simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false]
  abel

variable (p : Model) {i j k l : Vec} {ks : ℝ}
def score (ks : ℝ) (j : Vec) (q : Bool) : Block :=
  fun a v => out p j q a v - (ks:ℂ)^2 * spatialValue p (mag j) q a v

def part (i j : Vec) (q : Bool) (u : Bool) (c : Cutoffs) :=
  sumAt (index p.m u) (rawAt c p i j q)

theorem direct_read (hj : 0 < mag j) (eq : mag i = mag j) (mass : mag (i+j)=ks)
    (q u : Bool) :
    Reads (part p i j q u) (sumAt (index p.m u) (score p ks j q)) := by
  let v := index p.m u
  have hv : v^2 = p.m^2 := by cases u <;> simp [v,index]
  have h (a : Bool) := (read_raw p hj eq q a hv).add ((read_spatial p i j q a v hj).scale (-1))
  have m := (h true).add (h false)
  simp only [neg_one_mul,mass,← sub_eq_add_neg] at m
  apply reads_window m
  intro c _
  simp only [part,sumAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cutBranch,localCT,phase,
    MWZ.sign,ite_true,Bool.false_eq_true,ite_false,common,v]
  ring

def nonlocalRaw (ks : ℝ) (i j k l : Vec) (q u : Bool) : InIn.Reg := fun e r =>
  (amp ks p.m true u * amp ks p.m false u) *
    (observation (part p i j q u) e r * observation (part p k l (!q) u) e r)

theorem nonlocal_read (hj : 0 < mag j) (hl : 0 < mag l)
    (ij : mag i = mag j) (kl : mag k = mag l)
    (left : mag (i+j)=ks) (right : mag (k+l)=ks) (q u : Bool) :
    Evaluates (nonlocalRaw p ks i j k l q u)
      (joinedAt ks p.m u (score p ks j q) (score p ks l (!q))) :=
  ((direct_read p hj ij left q u).2.mul (direct_read p hl kl right (!q) u).2).scale _

theorem split_raw (hj : 0 < mag j) (hl : 0 < mag l)
    (ij : mag i = mag j) (kl : mag k = mag l) (hs : 0 < ks)
    (q f : Bool) (w c : Cutoffs) :
    let X := rawAt w p i j q
    let Y := rawAt c p k l (!q)
    tensor (stub w p ks i j q) (stub c p ks k l (!q)) f =
      (∑ u : Bool, (amp ks p.m true u * amp ks p.m false u) *
        (part p i j q u w * part p k l (!q) u c)) +
      ∑ u : Bool, tensor (column ks p.m u X) (column ks p.m (!u) Y) f := by
  have hi : 0 < mag i := ij.symm ▸ hj
  have hk : 0 < mag k := kl.symm ▸ hl
  rw [actual w p hi hj _ hs,actual c p hk hl _ hs]
  exact separate_labels ks p.m f _ _
end MWZ.Moving
