module
public import MWZ.SwitchingReal
/-! Terminal values and logarithmic velocities of all four ordered and unordered contractions. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

lemma good_diff (a : Bool) (k m : ℝ) : Differentiable ℂ (Ray.good a k m) := by
  cases a
  · exact pos_diff _ _
  · exact neg_diff _ _

variable (g : Path w) (a b : Bool) (k m : ℝ)
def endIntegral (F : SourceFn) :=
  ∫ t, node g b F t * Ray.good b k m (g.z b t) ∂window w

lemma terminal (hw : w.a≤w.b) (F : SourceFn) :
    let Y := answer a b k m F.f (g.z b w.a) (g.z b w.b)
    Y (g.z a w.b) = Ray.bad b k m (g.z a w.b) * endIntegral g b k m F ∧
    deriv Y (g.z a w.b) = deriv (Ray.bad b k m) (g.z a w.b) * endIntegral g b k m F := by
  dsimp only
  have r : endIntegral g b k m F =
      prim (fun z => F.f z*Ray.good b k m z) (g.z b w.b) -
      prim (fun z => F.f z*Ray.good b k m z) (g.z b w.a) := by
    rw [← g.eval b (f:=fun z => F.f z*Ray.good b k m z) hw (F.diff.mul (good_diff b k m))]
    simp only [endIntegral,node,mul_assoc]
  rw [r]
  have l := pos_diff k m
  have u := neg_diff k m
  constructor
  · cases a <;> cases b <;> simp only [answer,part,QFT.InIn.propagator,Ray.bad,Ray.good,
      Bool.false_eq_true,ite_false,ite_true] <;> ring
  cases a <;> cases b
  · exact (chain_slope u l l u F.diff (fun _ => mul_comm _ _) _ _ _).trans
      (by simp only [chain,sub_self,mul_zero,add_zero];rfl)
  · exact (chain_slope l l u u F.diff (fun _ => rfl) _ _ _).trans
      (by unfold chain;rw [← mul_add,sub_add_sub_cancel'];rfl)
  · exact (chain_slope u u l l F.diff (fun _ => rfl) _ _ _).trans
      (by unfold chain;rw [← mul_add,sub_add_sub_cancel'];rfl)
  · exact (chain_slope l u u l F.diff (fun _ => mul_comm _ _) _ _ _).trans
      (by simp only [chain,sub_self,mul_zero,add_zero];rfl)

variable (p : Model) (j : Vec) (v : ℝ)
def projection (x : ℝ) (b : Bool) :=
  Δ v * Ray.bad b (mag j) p.m (LogPlane.edge x) -
    deriv (Ray.bad b (mag j) p.m) (LogPlane.edge x)

def combine (x : ℝ) (U : Bool → Bool → ℂ) :=
  (projection p j v x true * U true false + projection p j v x false * U false false) +
  (projection p j v x true * U true true + projection p j v x false * U false true)

def finalValue (e x : ℝ) (U : Bool → Bool → ℂ) :=
  let K := LogPlane.lamp a j false (LogPlane.edge x)
  factor e v (LogPlane.edge x) * (2*I*p.Λ*K*combine p j v x U +
    p.BG*(Δ v+ix p.l)*exp (-ix p.l*LogPlane.edge x)*K^2)

theorem at_end (hw : w.a≤w.b) (hg : g.z a w.b=LogPlane.edge w.b) (e d : ℝ) :
    surface p a v j g e d w.b = finalValue a p j v e w.b
      (fun b y => endIntegral g b (mag j) p.m (LogPlane.mix p b d false j y)) := by
  let f (b y : Bool) := child g p j d a b y
  let z := g.z a w.b
  let c (b y : Bool) := endIntegral g b (mag j) p.m (LogPlane.mix p b d false j y)
  have r (b y : Bool) : Δ v * f b y z - deriv (f b y) z =
      projection p j v w.b b * c b y := by
    have l := terminal g a b (mag j) p.m hw (LogPlane.mix p b d false j y)
    unfold projection
    rw [← hg]
    unfold f child c z
    rw [l.1,l.2]
    ring
  have u (y : Bool) := ((child_diff g p j d a true y z).hasDerivAt.add
    (child_diff g p j d a false y z).hasDerivAt)
  have q : Δ v * wave g p j d a z - deriv (wave g p j d a) z = combine p j v w.b c := by
    have dd : deriv (wave g p j d a) z =
        (deriv (f true false) z + deriv (f false false) z) +
        (deriv (f true true) z + deriv (f false true) z) := ((u false).add (u true)).deriv
    rw [dd,combine,← r,← r,← r,← r]
    unfold f wave
    ring
  unfold surface boundary Fields.P finalValue
  rw [q,hg]
end MWZ.Switching
