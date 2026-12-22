module
public import MWZ.AttachWeights
/-! A signed hard convolution. The weight may contain earlier hard
integrals, but the outer factors are independent of the inner label. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {i : Vec} {v r x : ℝ} {c : Cutoffs} {F : Bool → Wave}

lemma backwards (h : Wave) (x y : ℝ) (a b : Bool) :
    line y x b a (heavy (h y) (h x)) = line x y a b (heavy (h x) (h y)) := by
  rw [heavy_eq,heavy_eq]
  rcases lt_trichotomy x y with e|e|e
  · cases a <;> cases b <;> simp [QFT.InIn.propagator,e,not_lt_of_ge e.le,mul_comm]
  · subst y;cases a <;> cases b <;> simp [QFT.InIn.propagator,mul_comm]
  · cases a <;> cases b <;> simp [QFT.InIn.propagator,e,not_lt_of_ge e.le,mul_comm]

def link (p : Model) (i : Vec) (a b : Bool) (x y : ℝ) :=
  prop p i ![a,b] ![x,y] 0 1

def kernel (V : Vacuum r v) (c : Cutoffs) (F : Bool → Wave) (a : Bool) (x : ℝ) :=
  let w := c.window 0 v
  if a then OuterCut.ordered c.a c.b (forward w V.kernel (F false)) (F true) x
  else OuterCut.ordered c.a c.b (backward w V.kernel (F true)) (F false) x

def integrate (c : Cutoffs) (f : Bool → Wave) := ∑ b : Bool, ∫ y, f b y ∂window c

lemma collapse (hv : v^2=p.m^2) (hc : c.a≤c.b) (hi : mag i = r)
    (V : Vacuum r v) (eq : V.u = BD.Schlafli.mode r v)
    (h : ∀ b, Bulk.Reg (F b)) (a : Bool) (x : ℝ) (A : ℂ) {W : Bool → Wave}
    (hw : ∀ b y, y<0 → W b y = A * (MWZ.sign b * (I * F b y) * link p i a b x y)) :
    integrate c W = A * kernel V c F a x := by
  have j (b : Bool) : (∫ y, W b y ∂window c) =
      A * (MWZ.sign b * Dyson.insertion c V a b x (F b)) := by
    rw [Dyson.insertion,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(Dyson.conformal c).support] with y hy
    rw [hw b y ((Dyson.conformal c).negative y hy)]
    have e : link p i a b x y = line x y a b (heavy (V.u x) (V.u y)) := by
      rw [eq,Triad.same_mass hv,← hi]
      rfl
    rw [e]
    ring
  rw [integrate,Fintype.sum_bool,j,j,← mul_add]
  simp only [MWZ.sign,ite_true,one_mul,Bool.false_eq_true,ite_false,neg_one_mul,← sub_eq_add_neg]
  have d := any_time c V 0 x hc (h true) (h false)
  cases a
  · exact congrArg (A*·) d.2
  · exact congrArg (A*·) d.1
end MWZ.Attach
