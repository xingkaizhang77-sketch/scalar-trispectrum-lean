module
public import MWZ.TriadOuter
/-! One routing per topology. The external soft line is measured inside
the time integral, with the unaltered Appendix B hard prescriptions. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.External MWZ.Window Clock.Bulk.SK.Triangle
variable (p : Model) {m r t u : ℝ} (d h : ℂ) (D : Vacuum r (-m)) (E : Vacuum t (-m))
    (F : Vacuum u (-m)) (l : ℝ)

def inner (v : ℝ) (b : Bool) (c : Cutoffs) (K H : Wave) :=
  segment p v b c.a c.b (fun t => (-1/(t:ℂ))^4 * H t * K t)

def contact (t u : ℝ) (c : Cutoffs) :=
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  (8*((t:ℂ)*u*r)^2) *
    (inner p (-m) false c (Y.U.f*Y.V.f*Y.W.f) Y.w.P -
     inner p (-m) true c (X.U.f*X.V.f*X.W.f) X.w.P)

def bPart (t u : ℝ) (c : Cutoffs) :=
  -over p c D (bSource d h (plus l t u D.kernel c)) (bSource d h (minus l t u D.kernel c))

def ePart (t u : ℝ) (c : Cutoffs) :=
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  Triangle.norm r t u *
    (inner p (-m) false c (cross Y.V Y.W (dot t u r)) (returning l t u D d h c) -
     inner p (-m) true c (cross X.V X.W (dot t u r)) (incoming l t u D d h c))

def cPart (c : Cutoffs) :=
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  let A := incoming l t u D d h c
  let B := returning l t u D d h c
  (-over p c E (vel X.W.v*A) (vel Y.W.v*B) + -over p c F (vel X.V.v*A) (vel Y.V.v*B))

variable {p} {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : (-m)^2=p.m^2) {c : Cutoffs} (hc : c.a ≤ c.b)
    (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)

include hp ha hv hc
theorem d_eq (t u : ℝ) :
    contact p D l t u c = Triad.factor p (-m) * SK.extract l t u D.kernel c Sample.Q := by
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  dsimp only [contact,inner]
  erw [into hp ha hv false hc c.hb ((Y.U.cf.mul Y.V.cf).mul Y.W.cf) Y.w.cp,
    into hp ha hv true hc c.hb ((X.U.cf.mul X.V.cf).mul X.W.cf) X.w.cp]
  simp only [SK.extract,LinearMap.coe_mk,AddHom.coe_mk,Sample.Q,Window.avg,
    X,Y,SK.plus,SK.minus,Cutoffs.window]
  ring

theorem b_eq (t u : ℝ) :
    bPart p d h D l t u c = Triad.factor p (-m) * bPlacement d h D l t u c := by
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  have a : Bulk.Reg (bSource d h X) := clight X.w X.V X.W d h (dot t u r)
  have b : Bulk.Reg (bSource d h Y) := clight Y.w Y.V Y.W d h (dot t u r)
  rw [bPart,over_eq hp ha hv hc D a b,bPlacement,mul_neg]

omit hp ha hc in
include hh in
lemma mix_reg (t u : ℝ) (c : Cutoffs) :
    Bulk.Reg (incoming l t u D d h c) ∧ Bulk.Reg (returning l t u D d h c) := by
  have ne : -m ≠ 0 := by
    have hz : 0<p.m := Action.mu_pos p.principal
    intro z;rw [z] at hv;nlinarith
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  exact ⟨(shiftSol X.w X.U X.G d l h rfl hh).cont.congr (incoming_eq l t u D d h ne hh c),
    (shiftSol Y.w Y.U Y.G d l h rfl hh).cont.congr (returning_eq l t u D d h ne hh c)⟩

include hh
theorem e_eq (t u : ℝ) :
    ePart p d h D l t u c = Triad.factor p (-m) * fullE d h D l t u c := by
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  obtain ⟨a,b⟩ := mix_reg d h D l hv hh t u c
  dsimp only [ePart,inner]
  erw [into hp ha hv false hc c.hb (ccross Y.V Y.W (dot t u r)) b,
    into hp ha hv true hc c.hb (ccross X.V X.W (dot t u r)) a]
  simp only [fullE,X,Y,SK.plus,SK.minus,Cutoffs.window]
  ring

theorem c_eq :
    cPart p d h D E F l c = Triad.factor p (-m) * fullC d h D E F l c := by
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  obtain ⟨a,b⟩ := mix_reg d h D l hv hh t u c
  dsimp only [cPart,fullC]
  erw [over_eq hp ha hv hc E ((cvel X.W.cv).mul a) ((cvel Y.W.cv).mul b),
    over_eq hp ha hv hc F ((cvel X.V.cv).mul a) ((cvel Y.V.cv).mul b)]
  ring
end MWZ.Triad
