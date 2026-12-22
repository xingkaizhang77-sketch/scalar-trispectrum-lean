module
public import MWZ.OrigFlux

/-! A one-dimensional weak derivative on each internal line. The jump
is evaluated with the actual kernel normalization du*v - dv*u = η².
The two Wightman sectors have no ordering switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

def timesMode (k : ℂ) (H : Mode) : Mode :=
  ⟨fun x => k*H.val x,fun x => k*H.dot x⟩

lemma scaled {H : Mode} (h : CorrectDot H) (g : Reg H.dot) (k : ℂ) :
    CorrectDot (timesMode k H) ∧ Reg (timesMode k H).dot := by
  refine ⟨?_,continuousOn_const.mul g⟩
  intro x hx
  apply ((h x hx).const_mul k).congr_deriv
  simp only [timesMode]
  ring

/-- For a piecewise smooth H, the singular part of ∂H paired against
−U'/η². The following identity proves the weak product rule with
the test function supplied by the light leg. -/
def contact (U : Leg) (L R : Mode) (x : ℝ) :=
  (-U.v x / (x:ℂ)^2) * (R.val x - L.val x)

def regular (U : Leg) (L R : Mode) (a u b : ℝ) :=
  (∫ x in a..u, density U L x) + (∫ x in u..b, density U R x)

theorem weak (U : Leg) {L R : Mode} {a u b : ℝ}
    (ha : a < 0) (hu : u < 0) (hb : b < 0)
    (l : CorrectDot L) (g : Reg L.dot) (r : CorrectDot R) (j : Reg R.dot) :
    regular U L R a u b + contact U L R u = surface U R b - surface U L a := by
  rw [regular,ibp U ha hu l g,ibp U hu hb r j]
  unfold contact surface
  ring

variable {k m : ℝ} (K : Kernel k (Δ m)) (l : ℝ)
def selectEnd (dot : Bool) (H : Mode) (t : ℝ) := if dot then H.dot t else H.val t

/-- Ordered kernel u(max) v(min) with opposite rotations at the two ends.
The argument dot selects the cosmic derivative at the fixed endpoint. -/
def sideL (dot : Bool) (u : ℝ) :=
  timesMode (selectEnd dot (rotateLeg (-l) K.u K.du) u) (rotateLeg l K.v K.dv)
def sideR (dot : Bool) (u : ℝ) :=
  timesMode (selectEnd dot (rotateLeg (-l) K.v K.dv) u) (rotateLeg l K.u K.du)

lemma phases (z : ℂ) {x : ℝ} (h : x < 0) : power z x * power (-z) x = 1 := by
  have n := ofReal_ne_zero.mpr (neg_pos.mpr h).ne'
  rw [power,power,← cpow_add _ _ n,add_neg_cancel,cpow_zero]

theorem jump (dot : Bool) {u : ℝ} (hu : u < 0) :
    (sideR K l dot u).val u - (sideL K l dot u).val u =
      if dot then (u:ℂ)^3 else 0 := by
  have e : ix (-l) = -ix l := by simp [ix]
  have p := phases (ix l) hu
  cases dot <;> simp only [sideR,sideL,timesMode,rotateLeg,selectEnd,
    Clock.Bulk.logDeriv,e,Bool.false_eq_true,↓reduceIte]
  · ring
  · calc
      _ = (power (ix l) u * power (-ix l) u)*(u:ℂ)*(K.du u*K.v u-K.dv u*K.u u) := by ring
      _ = _ := by rw [K.wr u hu,p]; ring

theorem ordered_contact (U : Leg) (dot : Bool) {a u b : ℝ} (hm : m ≠ 0)
    (ha : a < 0) (hu : u < 0) (hb : b < 0) :
    regular U (sideL K l dot u) (sideR K l dot u) a u b +
      (if dot then (lightMode U).dot u else 0) =
    surface U (sideR K l dot u) b - surface U (sideL K l dot u) a := by
  have h : contact U (sideL K l dot u) (sideR K l dot u) u =
      if dot then (lightMode U).dot u else 0 := by
    rw [contact,jump K l dot hu]
    have n := ofReal_ne_zero.mpr hu.ne
    split
    · simp only [lightMode,vel]
      field_simp
    · ring
  rw [← h]
  have w (v d : Wave) (p : InIn.Free k (Δ m) v d) (s : ℂ) :=
    scaled (H := rotateLeg l v d) (fun _ hx => rotate_derivative l p hx)
      (rotate_ok l hm p).dot.reg s
  exact weak U ha hu hb (w _ _ K.hv _).1 (w _ _ K.hv _).2 (w _ _ K.hu _).1 (w _ _ K.hu _).2

theorem wightman (U : Leg) {H : Mode} {a u b : ℝ}
    (ha : a < 0) (hu : u < 0) (hb : b < 0) (h : CorrectDot H) (j : Reg H.dot) :
    regular U H H a u b = surface U H b - surface U H a := by
  simpa [contact] using weak U ha hu hb h j h j

end MWZ.Original.Bridge
