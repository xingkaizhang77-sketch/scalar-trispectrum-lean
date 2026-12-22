module
public import MWZ.LinkFace
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev Bond := Bool → ℝ → V
def ph (s : Bool) := I * sign s
def join (w : Cutoffs) (D : Bond) (v : V) : V :=
  fun b x => op w (fun s y => ph s * D b x s y * v s y)
def symmetry (D : Bond) := ∀ b x s y, D b x s y = D s y b x
def times (u v : V) : V := fun b x => u b x * v b x
variable {n : ℕ} {w : Cutoffs}
lemma ok.fix {F : KernelF (n+1)} (h : ok w F) (i : Fin (n+1)) (b : Bool)
    {x} (hx : inside w x) : ok w (sub i F b x) := h.subset i b hx (fun _ he => he)
lemma pull {F : KernelF (n+1)} (h : ok w F) (i : Fin (n+1))
    (c : ℂ) (D : Bond) (v : V) (s : Bool) (t : ℝ)
    (e : ∀ b x, inside w x → Window.sk (window w) (sub i F b x) =
      c * (ph b * D s t b x * v b x)) :
    Window.sk (window w) F = c * join w D v s t := by
  rw [sk_step h i,join,← op_scale]
  exact op_congr e

def tr (f : V) : Wave := fun t => ∑ b : Bool, ph b * f b t
lemma addTr (f g : V) : tr (f+g) = fun t => tr f t + tr g t := by
  funext t; simp [tr,mul_add,Finset.sum_add_distrib]

def pathA (u0 u1 : V) (D1 : Bond) : KernelF 2 := fun b t =>
    ph (b 0) * u0 (b 0) (t 0) *
    ph (b 1) * u1 (b 1) (t 1) *
    D1 (b 0) (t 0) (b 1) (t 1)
def rootsA (w : Cutoffs) (u0 u1 : V) (D1 : Bond) : V := fun a x =>
  u0 a x * (join (cap w x) D1 u1) a x +
  u1 a x * (join (cap w x) D1 u0) a x
lemma faceA0 {u0 u1 : V} {D1 : Bond}  (h : ok w (pathA u0 u1 D1)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 0 (pathA u0 u1 D1) a x) =
      ph a * (u0 a x * (join (cap w x) D1 u1) a x) := by
  refine (pull (h.face 0 a hx) 0 (ph a * u0 a x) D1 u1 a x ?_).trans (by ring)
  intro b1 t1 h1
  rw [sk_zero]
  change ph a * u0 a x * ph b1 * u1 b1 t1 * D1 a x b1 t1 = _
  ring
lemma faceA1 {u0 u1 : V} {D1 : Bond} (e1 : symmetry D1) (h : ok w (pathA u0 u1 D1)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 1 (pathA u0 u1 D1) a x) =
      ph a * (u1 a x * (join (cap w x) D1 u0) a x) := by
  refine (pull (h.face 1 a hx) 0 (ph a * u1 a x) D1 u0 a x ?_).trans (by ring)
  intro b0 t0 h0
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph a * u1 a x * D1 b0 t0 a x = _
  rw [e1 b0 t0 a x]
  ring
theorem rootA {u0 u1 : V} {D1 : Bond} (e1 : symmetry D1) (h : ok w (pathA u0 u1 D1)) :
    Has w (Window.sk (window w) (pathA u0 u1 D1)) (tr (rootsA w u0 u1 D1)) := by
  apply (sk_latest h).congr
  intro x hx
  simp only [Fin.sum_univ_succ,sector,Fintype.sum_bool,tr,rootsA]
  norm_num only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  simp only [faceA0 h _ hx,faceA1 e1 h _ hx]
  ring

def pathB (u0 u1 u2 : V) (D1 D2 : Bond) : KernelF 3 := fun b t =>
    ph (b 0) * u0 (b 0) (t 0) *
    ph (b 1) * u1 (b 1) (t 1) *
    ph (b 2) * u2 (b 2) (t 2) *
    D1 (b 0) (t 0) (b 1) (t 1) *
    D2 (b 1) (t 1) (b 2) (t 2)
def rootsB (w : Cutoffs) (u0 u1 u2 : V) (D1 D2 : Bond) : V := fun a x =>
  u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 u2))) a x +
  u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 u2) a x +
  u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x
lemma faceB0 {u0 u1 u2 : V} {D1 D2 : Bond}  (h : ok w (pathB u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 0 (pathB u0 u1 u2 D1 D2) a x) =
      ph a * (u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 u2))) a x) := by
  refine (pull (h.face 0 a hx) 0 (ph a * u0 a x) D1 (times u1 (join (cap w x) D2 u2)) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 0 a hx).fix 0 b1 h1) 0 (ph a * u0 a x * ph b1 * D1 a x b1 t1 * u1 b1 t1) D2 u2 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b2 t2 h2
  rw [sk_zero]
  change ph a * u0 a x * ph b1 * u1 b1 t1 * ph b2 * u2 b2 t2 * D1 a x b1 t1 * D2 b1 t1 b2 t2 = _
  ring
lemma faceB1 {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (h : ok w (pathB u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 1 (pathB u0 u1 u2 D1 D2) a x) =
      ph a * (u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 u2) a x) := by
  refine (pull (h.face 1 a hx) 0 (ph a * u1 a x * (join (cap w x) D2 u2) a x) D1 u0 a x ?_).trans (by ring)
  intro b0 t0 h0
  refine (pull ((h.face 1 a hx).fix 0 b0 h0) 0 (ph a * u1 a x * ph b0 * D1 a x b0 t0 * u0 b0 t0) D2 u2 a x ?_).trans (by ring)
  intro b2 t2 h2
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph a * u1 a x * ph b2 * u2 b2 t2 * D1 b0 t0 a x * D2 a x b2 t2 = _
  rw [e1 b0 t0 a x]
  ring
lemma faceB2 {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (h : ok w (pathB u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 2 (pathB u0 u1 u2 D1 D2) a x) =
      ph a * (u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x) := by
  refine (pull (h.face 2 a hx) 1 (ph a * u2 a x) D2 (times u1 (join (cap w x) D1 u0)) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 2 a hx).fix 1 b1 h1) 0 (ph a * u2 a x * ph b1 * D2 a x b1 t1 * u1 b1 t1) D1 u0 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b0 t0 h0
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph b1 * u1 b1 t1 * ph a * u2 a x * D1 b0 t0 b1 t1 * D2 b1 t1 a x = _
  rw [e1 b0 t0 b1 t1,e2 b1 t1 a x]
  ring
theorem rootB {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (h : ok w (pathB u0 u1 u2 D1 D2)) :
    Has w (Window.sk (window w) (pathB u0 u1 u2 D1 D2)) (tr (rootsB w u0 u1 u2 D1 D2)) := by
  apply (sk_latest h).congr
  intro x hx
  simp only [Fin.sum_univ_succ,sector,Fintype.sum_bool,tr,rootsB]
  norm_num only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  simp only [faceB0 h _ hx,faceB1 e1 h _ hx,faceB2 e1 e2 h _ hx]
  ring

def pathE (u0 u1 u2 : V) (D1 D2 : Bond) : KernelF 3 := fun b t =>
    ph (b 1) * u0 (b 1) (t 1) *
    ph (b 0) * u1 (b 0) (t 0) *
    ph (b 2) * u2 (b 2) (t 2) *
    D1 (b 1) (t 1) (b 0) (t 0) *
    D2 (b 0) (t 0) (b 2) (t 2)
def rootsE (w : Cutoffs) (u0 u1 u2 : V) (D1 D2 : Bond) : V := fun a x =>
  u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 u2))) a x +
  u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 u2) a x +
  u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x
lemma faceE0 {u0 u1 u2 : V} {D1 D2 : Bond}  (h : ok w (pathE u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 1 (pathE u0 u1 u2 D1 D2) a x) =
      ph a * (u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 u2))) a x) := by
  refine (pull (h.face 1 a hx) 0 (ph a * u0 a x) D1 (times u1 (join (cap w x) D2 u2)) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 1 a hx).fix 0 b1 h1) 0 (ph a * u0 a x * ph b1 * D1 a x b1 t1 * u1 b1 t1) D2 u2 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b2 t2 h2
  rw [sk_zero]
  change ph a * u0 a x * ph b1 * u1 b1 t1 * ph b2 * u2 b2 t2 * D1 a x b1 t1 * D2 b1 t1 b2 t2 = _
  ring
lemma faceE1 {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (h : ok w (pathE u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 0 (pathE u0 u1 u2 D1 D2) a x) =
      ph a * (u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 u2) a x) := by
  refine (pull (h.face 0 a hx) 0 (ph a * u1 a x * (join (cap w x) D2 u2) a x) D1 u0 a x ?_).trans (by ring)
  intro b0 t0 h0
  refine (pull ((h.face 0 a hx).fix 0 b0 h0) 0 (ph a * u1 a x * ph b0 * D1 a x b0 t0 * u0 b0 t0) D2 u2 a x ?_).trans (by ring)
  intro b2 t2 h2
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph a * u1 a x * ph b2 * u2 b2 t2 * D1 b0 t0 a x * D2 a x b2 t2 = _
  rw [e1 b0 t0 a x]
  ring
lemma faceE2 {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (h : ok w (pathE u0 u1 u2 D1 D2)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 2 (pathE u0 u1 u2 D1 D2) a x) =
      ph a * (u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x) := by
  refine (pull (h.face 2 a hx) 0 (ph a * u2 a x) D2 (times u1 (join (cap w x) D1 u0)) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 2 a hx).fix 0 b1 h1) 0 (ph a * u2 a x * ph b1 * D2 a x b1 t1 * u1 b1 t1) D1 u0 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b0 t0 h0
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph b1 * u1 b1 t1 * ph a * u2 a x * D1 b0 t0 b1 t1 * D2 b1 t1 a x = _
  rw [e1 b0 t0 b1 t1,e2 b1 t1 a x]
  ring
theorem rootE {u0 u1 u2 : V} {D1 D2 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (h : ok w (pathE u0 u1 u2 D1 D2)) :
    Has w (Window.sk (window w) (pathE u0 u1 u2 D1 D2)) (tr (rootsE w u0 u1 u2 D1 D2)) := by
  apply (sk_latest h).congr
  intro x hx
  simp only [Fin.sum_univ_succ,sector,Fintype.sum_bool,tr,rootsE]
  norm_num only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  simp only [faceE0 h _ hx,faceE1 e1 h _ hx,faceE2 e1 e2 h _ hx]
  ring

def pathC (u0 u1 u2 u3 : V) (D1 D2 D3 : Bond) : KernelF 4 := fun b t =>
    ph (b 2) * u0 (b 2) (t 2) *
    ph (b 0) * u1 (b 0) (t 0) *
    ph (b 1) * u2 (b 1) (t 1) *
    ph (b 3) * u3 (b 3) (t 3) *
    D1 (b 2) (t 2) (b 0) (t 0) *
    D2 (b 0) (t 0) (b 1) (t 1) *
    D3 (b 1) (t 1) (b 3) (t 3)
def rootsC (w : Cutoffs) (u0 u1 u2 u3 : V) (D1 D2 D3 : Bond) : V := fun a x =>
  u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 (times u2 (join (cap w x) D3 u3))))) a x +
  u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 (times u2 (join (cap w x) D3 u3))) a x +
  u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x * (join (cap w x) D3 u3) a x +
  u3 a x * (join (cap w x) D3 (times u2 (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))))) a x
lemma faceC0 {u0 u1 u2 u3 : V} {D1 D2 D3 : Bond}  (h : ok w (pathC u0 u1 u2 u3 D1 D2 D3)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 2 (pathC u0 u1 u2 u3 D1 D2 D3) a x) =
      ph a * (u0 a x * (join (cap w x) D1 (times u1 (join (cap w x) D2 (times u2 (join (cap w x) D3 u3))))) a x) := by
  refine (pull (h.face 2 a hx) 0 (ph a * u0 a x) D1 (times u1 (join (cap w x) D2 (times u2 (join (cap w x) D3 u3)))) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 2 a hx).fix 0 b1 h1) 0 (ph a * u0 a x * ph b1 * D1 a x b1 t1 * u1 b1 t1) D2 (times u2 (join (cap w x) D3 u3)) b1 t1 ?_).trans (by simp only [times]; ring)
  intro b2 t2 h2
  refine (pull (((h.face 2 a hx).fix 0 b1 h1).fix 0 b2 h2) 0 (ph a * u0 a x * ph b1 * D1 a x b1 t1 * u1 b1 t1 * ph b2 * D2 b1 t1 b2 t2 * u2 b2 t2) D3 u3 b2 t2 ?_).trans (by simp only [times]; ring)
  intro b3 t3 h3
  rw [sk_zero]
  change ph a * u0 a x * ph b1 * u1 b1 t1 * ph b2 * u2 b2 t2 * ph b3 * u3 b3 t3 * D1 a x b1 t1 * D2 b1 t1 b2 t2 * D3 b2 t2 b3 t3 = _
  ring
lemma faceC1 {u0 u1 u2 u3 : V} {D1 D2 D3 : Bond} (e1 : symmetry D1) (h : ok w (pathC u0 u1 u2 u3 D1 D2 D3)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 0 (pathC u0 u1 u2 u3 D1 D2 D3) a x) =
      ph a * (u1 a x * (join (cap w x) D1 u0) a x * (join (cap w x) D2 (times u2 (join (cap w x) D3 u3))) a x) := by
  refine (pull (h.face 0 a hx) 1 (ph a * u1 a x * (join (cap w x) D2 (times u2 (join (cap w x) D3 u3))) a x) D1 u0 a x ?_).trans (by ring)
  intro b0 t0 h0
  refine (pull ((h.face 0 a hx).fix 1 b0 h0) 0 (ph a * u1 a x * ph b0 * D1 a x b0 t0 * u0 b0 t0) D2 (times u2 (join (cap w x) D3 u3)) a x ?_).trans (by ring)
  intro b2 t2 h2
  refine (pull (((h.face 0 a hx).fix 1 b0 h0).fix 0 b2 h2) 0 (ph a * u1 a x * ph b0 * D1 a x b0 t0 * u0 b0 t0 * ph b2 * D2 a x b2 t2 * u2 b2 t2) D3 u3 b2 t2 ?_).trans (by simp only [times]; ring)
  intro b3 t3 h3
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph a * u1 a x * ph b2 * u2 b2 t2 * ph b3 * u3 b3 t3 * D1 b0 t0 a x * D2 a x b2 t2 * D3 b2 t2 b3 t3 = _
  rw [e1 b0 t0 a x]
  ring
lemma faceC2 {u0 u1 u2 u3 : V} {D1 D2 D3 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (h : ok w (pathC u0 u1 u2 u3 D1 D2 D3)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 1 (pathC u0 u1 u2 u3 D1 D2 D3) a x) =
      ph a * (u2 a x * (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))) a x * (join (cap w x) D3 u3) a x) := by
  refine (pull (h.face 1 a hx) 0 (ph a * u2 a x * (join (cap w x) D3 u3) a x) D2 (times u1 (join (cap w x) D1 u0)) a x ?_).trans (by ring)
  intro b1 t1 h1
  refine (pull ((h.face 1 a hx).fix 0 b1 h1) 0 (ph a * u2 a x * ph b1 * D2 a x b1 t1 * u1 b1 t1 * (join (cap w x) D3 u3) a x) D1 u0 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b0 t0 h0
  refine (pull (((h.face 1 a hx).fix 0 b1 h1).fix 0 b0 h0) 0 (ph a * u2 a x * ph b1 * D2 a x b1 t1 * u1 b1 t1 * ph b0 * D1 b1 t1 b0 t0 * u0 b0 t0) D3 u3 a x ?_).trans (by ring)
  intro b3 t3 h3
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph b1 * u1 b1 t1 * ph a * u2 a x * ph b3 * u3 b3 t3 * D1 b0 t0 b1 t1 * D2 b1 t1 a x * D3 a x b3 t3 = _
  rw [e1 b0 t0 b1 t1,e2 b1 t1 a x]
  ring
lemma faceC3 {u0 u1 u2 u3 : V} {D1 D2 D3 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (e3 : symmetry D3) (h : ok w (pathC u0 u1 u2 u3 D1 D2 D3)) (a : Bool) {x} (hx : inside w x) :
    Window.sk (window (cap w x)) (sub 3 (pathC u0 u1 u2 u3 D1 D2 D3) a x) =
      ph a * (u3 a x * (join (cap w x) D3 (times u2 (join (cap w x) D2 (times u1 (join (cap w x) D1 u0))))) a x) := by
  refine (pull (h.face 3 a hx) 1 (ph a * u3 a x) D3 (times u2 (join (cap w x) D2 (times u1 (join (cap w x) D1 u0)))) a x ?_).trans (by ring)
  intro b2 t2 h2
  refine (pull ((h.face 3 a hx).fix 1 b2 h2) 0 (ph a * u3 a x * ph b2 * D3 a x b2 t2 * u2 b2 t2) D2 (times u1 (join (cap w x) D1 u0)) b2 t2 ?_).trans (by simp only [times]; ring)
  intro b1 t1 h1
  refine (pull (((h.face 3 a hx).fix 1 b2 h2).fix 0 b1 h1) 0 (ph a * u3 a x * ph b2 * D3 a x b2 t2 * u2 b2 t2 * ph b1 * D2 b2 t2 b1 t1 * u1 b1 t1) D1 u0 b1 t1 ?_).trans (by simp only [times]; ring)
  intro b0 t0 h0
  rw [sk_zero]
  change ph b0 * u0 b0 t0 * ph b1 * u1 b1 t1 * ph b2 * u2 b2 t2 * ph a * u3 a x * D1 b0 t0 b1 t1 * D2 b1 t1 b2 t2 * D3 b2 t2 a x = _
  rw [e1 b0 t0 b1 t1,e2 b1 t1 b2 t2,e3 b2 t2 a x]
  ring
theorem rootC {u0 u1 u2 u3 : V} {D1 D2 D3 : Bond} (e1 : symmetry D1) (e2 : symmetry D2) (e3 : symmetry D3) (h : ok w (pathC u0 u1 u2 u3 D1 D2 D3)) :
    Has w (Window.sk (window w) (pathC u0 u1 u2 u3 D1 D2 D3)) (tr (rootsC w u0 u1 u2 u3 D1 D2 D3)) := by
  apply (sk_latest h).congr
  intro x hx
  simp only [Fin.sum_univ_succ,sector,Fintype.sum_bool,tr,rootsC]
  norm_num only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show (2:Fin 3).succ = 3 by rfl]
  simp only [faceC0 h _ hx,faceC1 e1 h _ hx,faceC2 e1 e2 h _ hx,faceC3 e1 e2 e3 h _ hx]
  ring
end MWZ.Link

