module
public import MWZ.MoveHalf
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} {ks : ℝ} (q : Bool)
def correct (ks : ℝ) (i j : Vec) (q : Bool) (w : Cutoffs) :=
  weighted ks p.m fun a v =>
    restore p i j q a v w + localCT p j q a v w - common p i j q a v w

def realSide (ks : ℝ) (i j : Vec) (q : Bool) (e r : ℝ) : Data :=
  fun b a => observation (fun w => stub w p ks i j q b a + correct p ks i j q w b a) e r

def answer (ks : ℝ) (j : Vec) (q : Bool) :=
  weighted ks p.m (out p j q)

theorem real_side (hj : 0 < mag j) (eq : mag i = mag j) (hs : 0 < ks) (b a : Bool) :
    Evaluates (fun e r => realSide p ks i j q e r b a) (answer p ks j q b a) := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have h (u : Bool) := (read_raw p hj eq q a (v := index p.m u)
    (by cases u <;> simp [index])).scale (amp ks p.m b u)
  have z := (h true).add (h false)
  suffices t : Reads (fun w => stub w p ks i j q b a + correct p ks i j q w b a) (answer p ks j q b a) from t.2
  simp only [answer,weighted,Fintype.sum_bool]
  apply reads_window z
  intro w _
  simp only [actual w p hi hj q hs,correct,weighted,Fintype.sum_bool,cutBranch,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul]
  ring

theorem ray_side (hj : 0 < mag j) (ks : ℝ) (b a : Bool) :
    Evaluates (fun e r => Ray.dataAt p e r ks (mag j) q b a) (answer p ks j q b a) := by
  have h (u : Bool) :=
    ((Ray.evaluate (Split.endpoint p q (index p.m u)) (iphase a)).scale
      (phase a * size (mag j) (Split.endpoint p q (index p.m u)).w)).scale (amp ks p.m b u)
  simp only [answer,weighted,Fintype.sum_bool,out]
  apply (Evaluates.add (h true) (h false)).congr
  intro e r hr hs
  rw [← Ray.mirror p e ks hj hr hs q]
  simp only [Ray.branchRead,weighted,Fintype.sum_bool,phase,size]
  ring

lemma raw_sum (hj : 0 < mag j) (eq : mag i = mag j) (hs : 0 < ks) (b : Bool) :
    Reads (fun w => stub w p ks i j q b true + stub w p ks i j q b false +
      spatialEnd w p ks i j q b true + spatialEnd w p ks i j q b false)
      (answer p ks j q b true + answer p ks j q b false) := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have h (a u : Bool) := (read_raw p hj eq q a (v := index p.m u)
    (by cases u <;> simp [index])).scale (amp ks p.m b u)
  simp only [answer,weighted,Fintype.sum_bool]
  apply reads_window (((h true true).add (h true false)).add ((h false true).add (h false false)))
  intro w _
  simp only [actual w p hi hj q hs,spatialEnd,weighted,Fintype.sum_bool,cutBranch,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,localCT,common,restore,phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring
end MWZ.Moving
