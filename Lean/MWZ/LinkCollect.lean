module
public import MWZ.LinkArm
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
def L1 (S : Setup) (z : Bool) (p : Vec) (b : Bool) (t : ℝ) :=
  P S z t * atB (arm1 S (lam S z) (d z) p) b t
def L2 (S : Setup) (z : Bool) (p q : Vec) (b : Bool) (t : ℝ) :=
  P S z t * atB (arm2 S (lam S z) (d z) p q) b t
def L3 (S : Setup) (z : Bool) (p q r : Vec) (b : Bool) (t : ℝ) :=
  P S z t * atB (arm3 S (lam S z) (d z) p q r) b t

def sites (S : Setup) (p q r s : Vec) (b : Bool) (t : ℝ) : ℂ :=
  F S false p b t * L3 S true q r s b t +
  F S true p b t * L3 S false q r s b t +
  F S false q b t * L3 S true p r s b t +
  F S true q b t * L3 S false p r s b t +
  F S false r b t * L3 S true p q s b t +
  F S true r b t * L3 S false p q s b t +
  F S false s b t * L3 S true p q r b t +
  F S true s b t * L3 S false p q r b t +
  H S false p q b t * L2 S true r s b t +
  H S true p q b t * L2 S false r s b t +
  H S false p r b t * L2 S true q s b t +
  H S true p r b t * L2 S false q s b t +
  H S false p s b t * L2 S true q r b t +
  H S true p s b t * L2 S false q r b t +
  H S false q r b t * L2 S true p s b t +
  H S true q r b t * L2 S false p s b t +
  H S false q s b t * L2 S true p r b t +
  H S true q s b t * L2 S false p r b t +
  H S false r s b t * L2 S true p q b t +
  H S true r s b t * L2 S false p q b t +
  T S false p q r b t * L1 S true s b t +
  T S true p q r b t * L1 S false s b t +
  T S false p q s b t * L1 S true r b t +
  T S true p q s b t * L1 S false r b t +
  T S false p r s b t * L1 S true q b t +
  T S true p r s b t * L1 S false q b t +
  T S false q r s b t * L1 S true p b t +
  T S true q r s b t * L1 S false p b t +
  U S p b t * L1 S true q b t * L2 S false r s b t +
  U S p b t * L1 S false q b t * L2 S true r s b t +
  U S p b t * L1 S true r b t * L2 S false q s b t +
  U S p b t * L1 S false r b t * L2 S true q s b t +
  U S p b t * L1 S true s b t * L2 S false q r b t +
  U S p b t * L1 S false s b t * L2 S true q r b t +
  U S q b t * L1 S true p b t * L2 S false r s b t +
  U S q b t * L1 S false p b t * L2 S true r s b t +
  U S q b t * L1 S true r b t * L2 S false p s b t +
  U S q b t * L1 S false r b t * L2 S true p s b t +
  U S q b t * L1 S true s b t * L2 S false p r b t +
  U S q b t * L1 S false s b t * L2 S true p r b t +
  U S r b t * L1 S true p b t * L2 S false q s b t +
  U S r b t * L1 S false p b t * L2 S true q s b t +
  U S r b t * L1 S true q b t * L2 S false p s b t +
  U S r b t * L1 S false q b t * L2 S true p s b t +
  U S r b t * L1 S true s b t * L2 S false p q b t +
  U S r b t * L1 S false s b t * L2 S true p q b t +
  U S s b t * L1 S true p b t * L2 S false q r b t +
  U S s b t * L1 S false p b t * L2 S true q r b t +
  U S s b t * L1 S true q b t * L2 S false p r b t +
  U S s b t * L1 S false q b t * L2 S true p r b t +
  U S s b t * L1 S true r b t * L2 S false p q b t +
  U S s b t * L1 S false r b t * L2 S true p q b t +
  G S p q b t * L1 S true r b t * L1 S false s b t +
  G S p q b t * L1 S false r b t * L1 S true s b t +
  G S p r b t * L1 S true q b t * L1 S false s b t +
  G S p r b t * L1 S false q b t * L1 S true s b t +
  G S p s b t * L1 S true q b t * L1 S false r b t +
  G S p s b t * L1 S false q b t * L1 S true r b t +
  G S q r b t * L1 S true p b t * L1 S false s b t +
  G S q r b t * L1 S false p b t * L1 S true s b t +
  G S q s b t * L1 S true p b t * L1 S false r b t +
  G S q s b t * L1 S false p b t * L1 S true r b t +
  G S r s b t * L1 S true p b t * L1 S false q b t +
  G S r s b t * L1 S false p b t * L1 S true q b t

lemma rc (S : Setup) (z : Bool) (t : ℝ) (ht : t < 0) (x y : ℂ) :
    P S z t * x * (P S (!z) t * y) = x * y := by
  rw [mul_mul_mul_comm,phasePair S z t ht,one_mul]
lemma rc3 (S : Setup) (z : Bool) (t : ℝ) (ht : t < 0) (x y a : ℂ) :
    a * (P S z t * x) * (P S (!z) t * y) = a * (x * y) := by
  rw [mul_assoc,rc S z t ht]
def ev1 (S : Setup) (l : ℝ) (x : ℂ) (p : Vec) (t : ℝ) := (arm1 S l x p).eval.f t
lemma ev1_eq (S : Setup) (l : ℝ) (x : ℂ) (p : Vec) (t : ℝ) :
    (arm1 S l x p).eval.f t = ev1 S l x p t := rfl
def ev2 (S : Setup) (l : ℝ) (x : ℂ) (p q : Vec) (t : ℝ) := (arm2 S l x p q).eval.f t
lemma ev2_eq (S : Setup) (l : ℝ) (x : ℂ) (p q : Vec) (t : ℝ) :
    (arm2 S l x p q).eval.f t = ev2 S l x p q t := rfl
def ev3 (S : Setup) (l : ℝ) (x : ℂ) (p q r : Vec) (t : ℝ) := (arm3 S l x p q r).eval.f t
lemma ev3_eq (S : Setup) (l : ℝ) (x : ℂ) (p q r : Vec) (t : ℝ) :
    (arm3 S l x p q r).eval.f t = ev3 S l x p q r t := rfl
lemma b0 (S : Setup) (l : ℝ) (t : ℝ) : (bare S l).eval.f t = chi S l := rfl

set_option maxHeartbeats 6500000 in
theorem collect (S : Setup) (p q r s : Vec) (b : Bool) {t : ℝ} (ht : t < 0) :
    onBranch S p q r s b t =
    contactCoeff S * lightProd p q r s b t + sites S p q r s b t := by
  have h : I^4=1 := by rw [show 4=2*2 by rfl,pow_mul,I_sq]; norm_num
  have h1 := rc S true t ht
  have h2 := rc S false t ht
  have h3 := rc3 S true t ht
  have h4 := rc3 S false t ht
  simp only [Bool.not_true,Bool.not_false] at h1 h2 h3 h4
  simp only [sites,L1,L2,L3,F,H,T,h1,h2,h3,h4]
  simp only [onBranch,endSum,atB_eq,mid,mid2,E.withZero,E.add,E.mul,b0,ev1_eq,ev2_eq,ev3_eq,Late.ext,
    lightProd,contactCoeff,show lam S true=S.l from rfl,show lam S false= -S.l from rfl,
    show d true= -I from rfl,show d false=I from rfl,K,U,G,neg_neg,
    Even.neg_pow (show Even 4 from ⟨2,rfl⟩),h]
  ring
end MWZ.Link

