module
public import MWZ.ExchangeChargedPlaced
public import MWZ.ExchangeSurfaceECombine
/-! Match the charged current to the Appendix B reading with the precise
normalization of the Wick kernels. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox MWZ.ExchangePinch Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom} {F : Bool → Wave} {w : Cutoffs}

def ReferenceValue (p : Model) (c : Bool) (r t : ℝ) (j : Vec) (v : ℝ) :=
  SK.Reads (fun w => ∫ x in w.a..w.b, cost p c v (W r v (source p c r t j) x))
    (limit p c r t j v)

lemma window_cost (p : Model) (c : Bool) (V : Vacuum r v) (hn : v≠0)
    (hw : w.a≤w.b) (h : ∀ b, Reg (F b)) :
    (∫ x in w.a..w.b, cost p c v (W r v F x)) =
    ExchangePinch.factor p c * Triad.factor p v * Triangle.outerValue w V (F true) (F false) := by
  rw [Triangle.outerValue_eq w V _ _ hw (h true) (h false) hn]
  simp only [cost,W,Bulk.pinch,OuterCut.source,Window.mass,Cutoffs.window,
    Pi.mul_apply,intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub
    ((rightReg r v true (h true)).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable
    ((rightReg r v false (h false)).mono (InIn.negInterval w.ha w.hb)).intervalIntegrable]
  simp only [Clock.rhs,Dyson.leg,Dyson.branchSign,ite_true,Bool.false_eq_true,ite_false]
  simp only [mul_assoc,mul_left_comm,mul_comm]

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (hv : v^2=p.m^2)
include h hp ha sh hv

lemma referenceB (j : ReferenceValue p false r t (K 1) v) :
    SK.Reads (Attach.integralB p (f 0) K v) (Attach.norm p * limit p false r t (K 1) v) := by
  apply reads_window (SK.Reads.scale j (Attach.norm p))
  intro w hw
  let V := BD.Schlafli.vacuum sh.pr (Attach.nz hv)
  have ve : V.u = BD.Schlafli.mode r v := rfl
  have reg (b : Bool) : Reg (Attach.sourceB p r t i b) := src_reg p b
  have e (a : Bool) (x) (hx : x<0) := Attach.collapse hv hw sh.S V ve reg a x
    (Attach.current p r a x * Attach.wave p v x) (W := Attach.rawTermB p (f 0) K v a x)
    (fun b _ hy => Attach.densityB h hp ha hv sh a b hx hy)
  have l : Attach.integralB p (f 0) K v w =
      (Triad.factor p v * (I * Bulk.cubic (Attach.d p) p.l)) *
      Triangle.outerValue w V (Attach.sourceB p r t i true) (Attach.sourceB p r t i false) := by
    apply Attach.sweep_eq V (Attach.nz hv) hw reg
    intro a x hx
    rw [e a x hx,Attach.current,Attach.wave]
    ring
  rw [l,Pi.smul_apply,smul_eq_mul]
  rw [show source p false r t (K 1) = Attach.sourceB p r t i from by rw [← sh.U];rfl]
  rw [window_cost p false V (Attach.nz hv) hw reg]
  simp only [Attach.norm,ExchangePinch.factor,bFactor,Bool.false_eq_true,ite_false,MWZ.sign,ite_true]
  have hn := ofReal_ne_zero.mpr ha
  have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
  field_simp

end MWZ.ExchangeCharged
