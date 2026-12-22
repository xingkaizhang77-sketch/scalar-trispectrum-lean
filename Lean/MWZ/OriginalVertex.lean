module
public import MWZ.OriginalDecay

/-! Original-variable vertices in section 4. Spatial scalar products
include both factors of i from the Fourier gradients. A dot is -η d/dη. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original

structure Mode where
  val : Wave
  dot : Wave

structure LightOK (U : Mode) : Prop where
  val : Falls 0 U.val
  dot : Falls 4 U.dot
structure HeavyOK (U : Mode) : Prop where
  val : Falls 3 U.val
  dot : Falls 3 U.dot

def lightLeg (p : Window.Vec) (s : Bool) : Mode :=
  ⟨Window.external p false s, vel (Window.external p true s)⟩

lemma light_ok {p : Window.Vec} (hp : 0 < Window.mag p) (s : Bool) :
    LightOK (lightLeg p s) := by
  constructor
  · have h := Window.leg_cont p false s
    refine ⟨h.continuousOn,?_⟩
    simpa only [pow_zero] using!
      (((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))).isBigO_one ℝ)
  · apply Falls.quadratic
    · exact cvel (Window.leg_cont p true s).continuousOn
    have h := light_jet (Window.mag p) (Dyson.branchSign s) (extNorm (Window.mag p))
      (Dyson.branch_sq s)
    apply h.slope.neg_left.congr' _ (EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have e : Window.external p true s x = (Dyson.leg (Window.mag p) s).v x :=
      Dyson.slope_eq (fun _ => Window.mag p) (i := 0) hp s hx
    change -(x * (Dyson.leg (Window.mag p) s).v x) =
      -(x:ℂ) * Window.external p true s x
    rw [e,neg_mul]

/-- A free massive mode with its original field phase. The sign of l can
be reversed independently of conjugating the uncharged mode. -/
def rotateLeg (l : ℝ) (u v : Wave) : Mode :=
  ⟨fun x => power (ix l) x * u x,
    fun x => power (ix l) x * (-ix l * u x - Clock.Bulk.logDeriv v x)⟩

lemma rotate_derivative {k m : ℝ} {u v : Wave} (l : ℝ)
    (h : InIn.Free k (Δ m) u v) {x : ℝ} (hx : x < 0) :
    HasDerivAt (rotateLeg l u v).val (-(rotateLeg l u v).dot x / (x:ℂ)) x := by
  apply ((power_deriv (ix l) x hx).mul (h.d x hx)).congr_deriv
  have hn := ofReal_ne_zero.mpr hx.ne
  simp only [rotateLeg,Clock.Bulk.logDeriv]
  field_simp
  ring

lemma rotate_ok {k m : ℝ} {u v : Wave} (l : ℝ) (hm : m ≠ 0)
    (h : InIn.Free k (Δ m) u v) : HeavyOK (rotateLeg l u v) := by
  have U := controlled (f := u) (fun x hx => (h.d x hx).continuousAt.continuousWithinAt)
    (free_control h hm (-1)).1
  have V := controlled (f := Clock.Bulk.logDeriv v)
    (continuous_ofReal.continuousOn.mul
      (fun x hx => (h.dd x hx).continuousAt.continuousWithinAt))
    (free_control h hm (-1)).2
  exact ⟨(phase l).mul U,(phase l).mul ((U.scale (-ix l)).sub V)⟩

def bar (H : Mode) : Mode := ⟨fun t => conj (H.val t),fun t => conj (H.dot t)⟩
def massive (l m k : ℝ) (flip : Bool) :=
  let H := rotateLeg (if flip then -l else l) (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m)
  if flip then bar H else H

theorem massive_ok {m k : ℝ} (l : ℝ) (flip : Bool) (hm : 0 < m) (hk : 0 < k) :
    HeavyOK (massive l m k flip) := by
  have e := rotate_ok (if flip then -l else l) hm.ne' (BD.Schlafli.free hk hm.ne')
  cases flip
  · exact e
  · exact ⟨e.val.bar,e.dot.bar⟩

def grad (p : ℂ) (U V : Mode) : Wave :=
  fun t => -(U.dot t * V.dot t) - p*(t:ℂ)^2*(U.val t * V.val t)

lemma time2 : Falls 4 (fun t => (t:ℂ)^2) := by
  apply Falls.quadratic (continuous_ofReal.pow 2).continuousOn
  apply Asymptotics.IsBigO.of_bound 1
  exact .of_forall fun t => by simp

variable {U V H J : Mode}
lemma grad_ll (p : ℂ) (u : LightOK U) (v : LightOK V) :
    Falls 4 (grad p U V) := by
  simpa only [neg_one_mul] using!
    (((u.dot.mul v.dot).weaken (m := 4) (by decide)).scale (-1)).sub
      ((time2.scale p).mul (u.val.mul v.val))

lemma grad_lh (p : ℂ) (u : LightOK U) (h : HeavyOK H) :
    Falls 7 (grad p U H) := by
  simpa only [neg_one_mul] using!
    ((u.dot.mul h.dot).scale (-1)).sub ((time2.scale p).mul (u.val.mul h.val))

def direct (p : ℂ) (U V H : Mode) : Wave := fun t => grad p U V t * H.val t
def mixing (c l p : ℂ) (U H : Mode) : Wave :=
  fun t => (2*c*l)*(U.dot t*H.val t) - I*grad p U H t
def current (c l p q : ℂ) (U H J : Mode) : Wave :=
  fun t => (-I)*(grad p U J t * H.val t - grad q U H t * J.val t) +
    (2*c*l)*(U.dot t * (H.val t * J.val t))
def neutral (p : ℂ) (U V H J : Mode) : Wave :=
  fun t => grad p U V t * (H.val t * J.val t)

theorem direct_bound (p : ℂ) (u : LightOK U) (v : LightOK V) (h : HeavyOK H) :
    Falls 7 (direct p U V H) := (grad_ll p u v).mul h.val

theorem mixing_bound (c l p : ℂ) (u : LightOK U) (h : HeavyOK H) :
    Falls 7 (mixing c l p U H) :=
  ((u.dot.mul h.val).scale _).sub ((grad_lh p u h).scale _)

theorem current_bound (c l p q : ℂ) (u : LightOK U) (h : HeavyOK H) (j : HeavyOK J) :
    Falls 10 (current c l p q U H J) :=
  ((((grad_lh p u j).mul h.val).sub ((grad_lh q u h).mul j.val)).scale (-I)).add
    ((u.dot.mul (h.val.mul j.val)).scale _)

theorem neutral_bound (p : ℂ) (u : LightOK U) (v : LightOK V) (h : HeavyOK H) (j : HeavyOK J) :
    Falls 10 (neutral p U V H J) := (grad_ll p u v).mul (h.val.mul j.val)

end MWZ.Original
