module
public import MWZ.JetTotal
/-! The single-window finite part on the seven original assignments.
It is enough to subtract the divergent power of the direct contact.
No mixed moment is replaced by a reduced coefficient. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def ctOnly (j : Vec) (q : Bool) (w : Cutoffs) : Block :=
  fun b v => Branch.subterm p j q b v w
def actual (i j : Vec) (q : Bool) (w : Cutoffs) : Block :=
  rawAt w p i j q + ctOnly p j q w
def diff (i j : Vec) (q : Bool) (w : Cutoffs) : Block :=
  fun b v => Branch.surface p i j q b v w

lemma fix (i j : Vec) (q : Bool) (w : Cutoffs) :
    actual p i j q w + diff p i j q w = fp p i j q w := by
  funext b v
  simp only [actual,diff,Branch.surface,ctOnly,fp,Pi.add_apply]
  abel

lemma balanced (j : Vec) (q : Bool) (w : Cutoffs) (v : ℝ) :
    sumAt v (ctOnly p j q w) = 0 := by
  simp [ctOnly,Branch.subterm,sumAt,Moving.phase,MWZ.sign]

lemma weights (i j : Vec) (q : Bool) (w : Cutoffs) (v : ℝ) :
    sumAt v (diff p i j q w) = 0 := by
  have h := congrArg (sumAt v) (fix p i j q w)
  have e := balanced p j q w v
  have f := edge_sum p i j q w v
  simp only [sumAt,actual,fp,Pi.add_apply] at h e f ⊢
  linear_combination h - e + f

lemma moments {i j : Vec} (hj : 0 < mag j) (eq : mag i = mag j) (hl : 0<p.l) (q : Bool) :
    SideReads (diff p i j q) (Flux.residue p (mag j) q) p.m :=
  fun b u => Surface.read p hj q b eq hl u

lemma finite {i j : Vec} (hj : 0 < mag j) (eq : mag i = mag j) (z : i+j=0) (hl : 0<p.l)
    (q : Bool) : SideReads (actual p i j q) (out p j q - Flux.residue p (mag j) q) p.m := by
  intro b u
  have r := (read_fp p i j q hj eq z b u).add ((moments p hj eq hl q b u).scale (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at r
  simp only [Pi.sub_apply]
  convert r using 1
  funext w
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,← fix p i j q w]
  abel
end MWZ.Common
