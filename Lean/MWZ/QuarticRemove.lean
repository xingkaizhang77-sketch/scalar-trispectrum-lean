module
public import MWZ.QuarticMeasure
/-! The two late powers cancel in the contour sum. The resulting observable has two genuine successive limits. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed MWZ.OpenEnd Clock.InIn
variable (p : Model) (a : Bool) (v : ℝ) (W : Cutoffs) {j : Vec} (hj : mag j=1)

def surface (p : Model) (j : Vec) (v B : ℝ) :=
  Fields.shiftAt p 1 (-v) * (contactAt v true (plain p) true B (-j) j +
    contactAt v false (plain p) true B (-j) j)

def answer (p : Model) (j : Vec) (v : ℝ) :=
  Fields.shiftAt p 1 (-v) * (Branch.fixed (plain p) j true true v +
    Branch.fixed (plain p) j true false v)

variable (hv : v≠0)
include hj hv
lemma pole_limit (hw : -1 ≤ W.b) :
    Tendsto (fun e => val e W.b (env p a v)) pos0
      (𝓝 (Fields.shiftAt p 1 (-v) * contactAt v a (plain p) true W.b (-j) j)) := by
  simp_rw [pole_eq p a v W hj]
  have hl := hj.trans_gt one_pos
  apply Tendsto.const_mul
  apply Past.unweight _ (open_trio v a W hw (plain p) hl (neg_mag j) true (neg_add_cancel j) hv)
  intro x hx
  simp only [trio,Finset.mul_sum]
  exact HasDerivAt.fun_sum fun z _ => OpenEnd.derive v a W
    (fun X => direct_reg X (plain p) (-j) j true z)
    (direct_growth (plain p) hl ((neg_mag j).trans_gt hl) true z) x hx

lemma past_limit (hw : -1 ≤ B) (hb : B<0) :
    Tendsto (fun e => coeff p e B v) pos0 (𝓝 (surface p j v B)) := by
  let w : Cutoffs := ⟨-1,B,by norm_num,hb⟩
  rw [surface,mul_add]
  exact (pole_limit p true v w hj hv hw).add (pole_limit p false v w hj hv hw)

theorem future_limit : Tendsto (surface p j v) future (𝓝 (answer p j v)) := by
  have m (b : Bool) := Tie.contact_future (plain p) (hj.trans_gt one_pos)
    (neg_mag j) true b (neg_add_cancel j) v hv
  apply (((m true).add (m false)).const_mul (Fields.shiftAt p 1 (-v))).congr'
  filter_upwards with B
  unfold surface
  simp only [ctAt,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,ite_false]
  ring
end MWZ.Quartic
