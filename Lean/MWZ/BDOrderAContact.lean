module
public import MWZ.BDOrderAGreen
public import MWZ.SwitchingTerminal

/-! Application to the exact ordered lines on the two SK histories.
At finite endpoints a shared physical closing time glues both the
convolution and its first derivative. The jump of the derivative of
the kernel contributes on the same branch only. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.LogPlane MWZ.Window
open MWZ.Switching (eqOp trace)
set_option maxHeartbeats 1000000
variable {w : Cutoffs}

def line (g : Path w) (a b : Bool) (k m : ℝ) (F : SourceFn) :=
  answer a b k m F.f (g.z b w.a) (g.z b w.b)

def contact (a b : Bool) (F : SourceFn) (z : ℂ) :=
  if a=b then MWZ.sign a * (-I * (eta z)^3) * F.f z else 0

variable (g : Path w) (a b c : Bool) (k m : ℝ) (F : SourceFn)
theorem line_exact (x : ℝ) (hx : x∈Icc w.a w.b) :
    line g a b k m F (g.z a x) =
      ∫ y, g.jac b y * (F.f (g.z b y) * bond g a b k m x y) ∂window w :=
  (leaf_eval g a b k m F.diff hx).symm

lemma line_diff : Differentiable ℂ (line g a b k m F) :=
  answer_diff a b k m F.diff _ _

theorem glued (hw : w.a≤w.b) (j : g.z a w.b = g.z (!a) w.b) :
    line g a b k m F (g.z a w.b) = line g (!a) b k m F (g.z (!a) w.b) ∧
    deriv (line g a b k m F) (g.z a w.b) = deriv (line g (!a) b k m F) (g.z (!a) w.b) := by
  have e := Switching.terminal g a b k m hw F
  have f := Switching.terminal g (!a) b k m hw F
  unfold line
  rw [e.1,f.1,e.2,f.2,j]
  exact ⟨rfl,rfl⟩

theorem glued_ray (θ : ℝ) (hw : w.a≤w.b) :
    let h := Sector.ray w θ
    line h a b k m F (h.z a w.b) = line h (!a) b k m F (h.z (!a) w.b) ∧
    deriv (line h a b k m F) (h.z a w.b) = deriv (line h (!a) b k m F) (h.z (!a) w.b) :=
  glued _ a b k m F hw (by simp [Sector.ray,w.hb.ne])

theorem driven (hk : 0<k) (hm : m≠0) (z : ℂ) :
    eqOp (LogPlane.V k m) (line g a b k m F) z = contact a b F z :=
  Switching.answer_eq hk hm F.diff _ _ _ a b

/-- The SK sum of the inner mixing at either orientation, with both
derivative and non-derivative vertices allowed. -/
theorem mixed_source (p : Model) (j : Vec) (hj : 0<mag j) (q y : Bool) (z : ℂ) :
    let G := fun b => line g a b (mag j) p.m (LogPlane.mix p b 0 q j y)
    eqOp (LogPlane.V (mag j) p.m) (fun t => G true t + G false t) z =
      interaction p z (.mixing q y) * LogPlane.lamp a j y z := by
  dsimp only
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  rw [Switching.eq_add (line_diff _ _ _ _ _ _) (line_diff _ _ _ _ _ _),
      driven _ _ _ _ _ _ hj hm,driven _ _ _ _ _ _ hj hm]
  have nz : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero z)
  cases a <;> simp only [contact,MWZ.sign,LogPlane.mix,volumeTerm,↓reduceIte,Bool.false_eq_true,
    Bool.true_eq_false,zero_add,add_zero,ofReal_zero,zero_mul,exp_zero,mul_one] <;>
      field_simp <;> ring_nf <;> simp [I_sq]

/-- Exact reduction of the central vertex before the soft expansion.
The two contact terms come from the two distinct internal lines. -/
theorem vertex (i : Vec) (J : SourceFn) (s : ℝ)
    (hw : w.a≤w.b) (hs : 0<s) (hk : 0<k) (hm : m≠0) :
    let S := line g a b s m F
    let G := line g a c k m J
    trace g a (fun z =>
      let K := LogPlane.lamp a i false z
      volumeZ z * (2 * deriv S z * slope a i z * G z +
        (((k:ℂ)^2 - (mag i:ℂ)^2 - (s:ℂ)^2) * (eta z)^2 * S z * K * G z) +
        contact a b F z * K * G z - contact a c J z * S z * K)) =
    flux a i S G (g.z a w.b) - flux a i S G (g.z a w.a) := by
  have u := green a i s k m g hw (line_diff g a b s m F) (line_diff g a c k m J)
  dsimp only
  rw [← u]
  apply congrArg (trace g a)
  funext z
  rw [body,driven g a b s m F hs hm,driven g a c k m J hk hm]
end MWZ.BDOrderA
