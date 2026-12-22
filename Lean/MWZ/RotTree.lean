module
public import MWZ.RotLight
public import MWZ.RotSK
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



/-- Every momentum used by a heavy line must be nonzero for the BD
specialization. The general estimate uses only the free ODE and Wronskian. -/
structure Setup where
  a : ℝ
  ha : a < 0
  m : ℝ
  hm : m ≠ 0
  c : ℝ
  l : ℝ
  route : Vec → ℝ
  L : ∀ p, Kernel (route p) (Δ m)

def bdSetup (a m c l : ℝ) (ha : a < 0) (hm : m ≠ 0)
    (r : Vec → ℝ) (hr : ∀ p, 0 < r p) : Setup :=
  ⟨a,ha,m,hm,c,l,r,fun p => (BD.Schlafli.vacuum (hr p) hm).kernel⟩

/-- Fields with their external rotating phases removed. z is the actual
endpoint coefficient in this basis. Coefficients are stripped of α and
one inverse power of Λ per labelled light field. -/
structure Arm (z : ℂ) where
  run : Raw
  meet : ∀ b, run true b b = run false b b
  p : Packet
  same : agrees p run
  edge : Edge p.diag z

def Arm.extra {x : ℂ} (h : Arm x) (v : Arm 0) : Arm x :=
  ⟨fun s b t => h.run s b t + v.run s b t,fun b => by rw [h.meet,v.meet],
    .join h.p v.p,fun s _ _ hb ht => congrArg₂ (· + ·) (h.same s hb ht) (v.same s hb ht),by
    have r := h.edge.add v.edge
    rw [add_zero] at r
    exact r⟩

def chi (S : Setup) (l : ℝ) := SoftRetarded.weight l S.m 1 1
lemma chi_eq (S : Setup) (l : ℝ) : chi S l = χ 1 (-l) S.m := by
  simp [chi,SoftRetarded.weight,χ]

def bare (S : Setup) (l : ℝ) : Arm (chi S l) :=
  ⟨fun _ _ _ => chi S l, fun _ => rfl,
    .atom (fixed 1) (fixed (chi S l)) (fixed (chi S l)),by
    intro s b t _ _
    simp [Packet.atSK,fixed],by
    simpa [Edge,Packet.diag,Packet.atSK,fixed] using econst (chi S l)⟩

def direct (S : Setup) (l : ℝ) (P : Vec) (q : ℂ) (u v : Q 1) :
    Arm (q*chi S l) :=
  ⟨sk (S.L P) S.a l (modulate l (u.scale q)) (modulate l (v.scale q)),
    fun b => sk_turn _ _ _ _ _ b, line (S.L P) S.hm S.ha l (fixed 1) (u.scale q) (v.scale q),by
    intro s b t hb ht
    rw [line_sk _ _ _ _ _ _ _ s hb ht]
    exact one_mul _,by
    have r := line_edge (S.L P) S.hm S.ha l (u.scale q) (v.scale q)
    rw [show SoftRetarded.weight l S.m 1 (q*1) = q*chi S l by
      unfold chi SoftRetarded.weight
      ring] at r
    exact r⟩

def extraLine {x : ℂ} (S : Setup) (l : ℝ) (P : Vec) (u v : Q 0)
    (h : Arm x) : Arm 0 :=
  ⟨graft (S.L P) S.a l u v h.run,fun b => sk_turn _ _ _ _ _ b,
    attach (S.L P) S.hm S.ha l u v h.p,graft_agrees _ _ _ _ _ _ _ h.same,
    attach_edge _ _ _ _ _ _ _⟩

def current (S : Setup) : ℂ := -2*(1-(S.c:ℂ))*S.l
def pair (S : Setup) : ℂ := 2*(1-(S.c:ℂ))
def oneVertex {x : ℂ} (S : Setup) (l : ℝ) (P i : Vec) (h : Arm x) : Arm 0 :=
  extraLine S l P ((speed (mag i) true).fac (current S))
    ((speed (mag i) false).fac (current S)) h
def twoVertex {x : ℂ} (S : Setup) (l : ℝ) (P i j : Vec) (h : Arm x) : Arm 0 :=
  extraLine S l P ((gradient i j true).fac (pair S))
    ((gradient i j false).fac (pair S)) h

def light2 (i j : Vec) (s : Bool) : Q 1 :=
  ⟨((leg (mag i) s).prod (leg (mag j) s)).toW,
   by simpa only [one_mul] using ((leg (mag i) s).prod (leg (mag j) s)).jet⟩
def light3 (i j k : Vec) (s : Bool) : Q 1 :=
  ⟨((leg (mag i) s).prod (light2 j k s)).toW,
   by simpa only [one_mul] using ((leg (mag i) s).prod (light2 j k s)).jet⟩

/-- Distinguishable light legs. At each step the heavy line either ends
on an exponential source or crosses a one- or two-leg derivative vertex.
The latter can itself end on the homogeneous-in-space driven background. -/
def arm1 (S : Setup) (l : ℝ) (q : ℂ) (i : Vec) : Arm (q*chi S l) :=
  (direct S l i q (leg (mag i) true) (leg (mag i) false)).extra
    (oneVertex S l i i (bare S l))

def arm2 (S : Setup) (l : ℝ) (q : ℂ) (i j : Vec) : Arm (q^2*chi S l) :=
  let P := i+j
  direct S l P (q^2) (light2 i j true) (light2 i j false)
    |>.extra (oneVertex S l P i (arm1 S l q j))
    |>.extra (oneVertex S l P j (arm1 S l q i))
    |>.extra (twoVertex S l P i j (bare S l))

def arm3 (S : Setup) (l : ℝ) (q : ℂ) (i j k : Vec) : Arm (q^3*chi S l) :=
  let P := i+j+k
  direct S l P (q^3) (light3 i j k true) (light3 i j k false)
    |>.extra (oneVertex S l P i (arm2 S l q j k))
    |>.extra (oneVertex S l P j (arm2 S l q i k))
    |>.extra (oneVertex S l P k (arm2 S l q i j))
    |>.extra (twoVertex S l P i j (arm1 S l q k))
    |>.extra (twoVertex S l P i k (arm1 S l q j))
    |>.extra (twoVertex S l P j k (arm1 S l q i))

structure E (x : ℂ) where
  f : Wave
  reg : Reg f
  edge : Edge f x
def Arm.eval {x : ℂ} (u : Arm x) : E x := by
  let f : Wave := fun t => u.run true t t
  have h : EqOn f u.p.diag (Iio 0) := fun _ ht => (u.same true ht ht).symm
  refine ⟨f,u.p.reg.congr h,?_⟩
  unfold Edge at *
  apply u.edge.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg (· - x) (u.same true ht ht)
def E.mul {x y : ℂ} (u : E x) (v : E y) : E (x*y) :=
  ⟨fun t => u.f t*v.f t, u.reg.mul v.reg,u.edge.mul v.edge⟩
def E.add {x y : ℂ} (u : E x) (v : E y) : E (x+y) :=
  ⟨fun t => u.f t+v.f t,u.reg.add v.reg,u.edge.add v.edge⟩
def E.scale {x : ℂ} (u : E x) (z : ℂ) : E (z*x) :=
  ⟨fun t => z*u.f t,u.reg.const_mul z,(econst z).mul u.edge⟩
def E.withZero {x : ℂ} (u : E x) (h : x=0) : E 0 := ⟨u.f,u.reg,h ▸ u.edge⟩
def ext (p : Vec) (s : Bool) : E 1 :=
  ⟨(leg (mag p) s).f,(leg (mag p) s).reg,(leg (mag p) s).edge⟩
end MWZ.Late
