module
public import MWZ.BDPair
/-! Original interaction on a finite mixing window. The source at each
endpoint is kept as a jump in the slope of the hard Green solution. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw

structure Sign where
  v : ℂ
  sq : v^2 = 1
def pos : Sign := ⟨1,by norm_num⟩
def neg : Sign := ⟨-1,by norm_num⟩
def leg (r : ℝ) (s : Sign) := external r s.v s.sq
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (K : Kernel r (Δ m))
    (s t : Sign)

def src (r : ℝ) (s : Sign) : Wave := (coupled P) • drive P.l r s.v s.sq
def kick (r : ℝ) (s : Sign) (x : ℝ) :=
  I * conj P.BG/P.Λ * (-(leg r s).v x * power (ix P.l) x / (x:ℂ)^2)
def cu (r : ℝ) (s : Sign) (u : Wave) (x y : ℝ) := ∫ a in x..y, InIn.density u (src P r s) a
def whole (r : ℝ) (s : Sign) (u : Wave) :=
  cu P r s u w.a w.b + u w.b * kick P r s w.b - u w.a * kick P r s w.a

def midK : Kernel r (Δ m) :=
  { K with A := -K.v w.a * kick P r s w.a, B := K.u w.b * kick P r s w.b - whole P w r t K.u }

def center := (w.window 0 m).solve (midK P w K s t) (src P r s)
  (continuousOn_const.mul (drive_ok _ _ _ _))

def freePair (a b : ℂ) : Sol r (Δ m) 0 where
  f x := K.u x*a + K.v x*b
  v x := K.du x*a + K.dv x*b
  first x hx := ((K.hu.d x hx).mul_const _).add ((K.hv.d x hx).mul_const _)
  second x hx := by
    apply (((K.hu.dd x hx).mul_const a).add ((K.hv.dd x hx).mul_const b)).congr_deriv
    simp only [Pi.zero_apply]
    ring
  cf := continuousOn_const

def before := freePair K 0 (whole P w r s K.u - whole P w r t K.u)
def after := freePair K (whole P w r s K.v) (-whole P w r t K.u)

structure Join {k z : ℂ} {F G : Wave} (L : Sol k z F) (R : Sol k z G)
    (x : ℝ) (b : ℂ) : Prop where
  val : L.f x = R.f x
  slope : R.v x - L.v x = (x:ℂ)^2*b

theorem cuts :
    Join (before P w K s t) (center P w K s t) w.a (-kick P r s w.a) ∧
    Join (center P w K s t) (after P w K s t) w.b (kick P r s w.b) := by
  have a := K.wr _ w.ha
  have b := K.wr _ w.hb
  constructor <;> constructor <;>
    simp only [before,center,after,freePair,midK,whole,cu,Bulk.Window.solve,
      InIn.left,InIn.right,InIn.combine,Cutoffs.window,intervalIntegral.integral_same]
  · ring
  · rw [← a];ring
  · ring
  · rw [← b];ring

variable (p : MWZ.Window.Vec)
def piece (H : Mode) (x y : ℝ) := mixingTerm P p s.v s.sq H x y

/-- The actual two subintervals and the weak derivative at the turn.
For the two exterior intervals the contraction is a single free line. -/
inductive Region | early | inside | late
def same (d : Bool) (x : ℝ) : Region → ℂ
  | .early => piece P s p (sideR K P.l d x) w.a w.b
  | .inside => piece P s p (sideL K P.l d x) w.a x +
      piece P s p (sideR K P.l d x) x w.b +
      I*conj P.BG/P.Λ*(if d then (lightMode (leg (MWZ.Window.mag p) s)).dot x else 0)
  | .late => piece P s p (sideL K P.l d x) w.a w.b

def raw (j : Region) : Mode :=
  let a (d : Bool) (x : ℝ) := same P w K s p d x j - piece P t p (sideR K P.l d x) w.a w.b
  ⟨a false,a true⟩

lemma single {u v : Wave} (hf : InIn.Free r (Δ m) u v) (hm : m ≠ 0)
    (q : ℂ) {x y : ℝ} (hx : x < 0) (hy : y < 0) (hp : MWZ.Window.mag p = r) :
    piece P s p (timesMode q (rotateLeg P.l u v)) x y =
      q * (cu P r s u x y + u y * kick P r s y - u x * kick P r s x) := by
  obtain ⟨a,b⟩ := scaled (H := rotateLeg P.l u v) (fun _ h => rotate_derivative P.l hf h)
    (rotate_ok P.l hm hf).dot.reg q
  have c : ∀ x < 0, (timesMode q (rotateLeg P.l u v)).val x =
      power (ix P.l) x*(q*u x) := by intro i _;simp only [timesMode,rotateLeg];ring
  rw [piece,on_piece P p s.v s.sq a b _ c hx hy]
  simp only [hp,kick,leg,surface,timesMode,rotateLeg,cu,forcing,src,Pi.smul_apply,
    smul_eq_mul,InIn.density]
  rw [show (fun x => q*u x*drive P.l r s.v s.sq x/(x:ℂ)^4) =
      fun x => q*(u x*drive P.l r s.v s.sq x/(x:ℂ)^4) by funext;ring,
    show (fun x => u x*(coupled P * drive P.l r s.v s.sq x)/(x:ℂ)^4) =
      fun x => coupled P*(u x*drive P.l r s.v s.sq x/(x:ℂ)^4) by funext;ring,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

def pick (d : Bool) (x : ℝ) (U V : Wave) := selectEnd d (rotateLeg (-P.l) U V) x
def part (j : Region) (x : ℝ) : ℂ × ℂ :=
  match j with
  | .early => (0, whole P w r s K.u)
  | .inside => (-K.v w.a*kick P r s w.a + cu P r s K.v w.a x,
     K.u w.b*kick P r s w.b + cu P r s K.u x w.b)
  | .late => (whole P w r s K.v,0)

lemma same_eval (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) (d : Bool) (x : ℝ) (hx : x < 0)
    (j : Region) :
    same P w K s p d x j = pick P d x K.u K.du * (part P w K s j x).1 +
       pick P d x K.v K.dv * (part P w K s j x).2 := by
  cases j <;> simp only [part,same,sideR,sideL,pick]
  · rw [single P s p K.hu hm _ w.ha w.hb hp];simp [whole]
  · rw [single P s p K.hv hm _ w.ha hx hp, single P s p K.hu hm _ hx w.hb hp,hp]
    have h := jump K P.l d hx
    simp only [sideR,sideL,timesMode,rotateLeg] at h
    have e : (if d then (lightMode (leg r s)).dot x else 0) =
        (if d then (x:ℂ)^3 else 0) * (-(leg r s).v x/(x:ℂ)^2) := by
      have nx := ofReal_ne_zero.mpr hx.ne
      cases d <;> simp [lightMode,vel]
      field_simp
    rw [e,← h]
    unfold kick
    simp only [rotateLeg]
    ring
  · rw [single P s p K.hv hm _ w.ha w.hb hp];simp [whole]

def field (f v : Wave) := rotateLeg (-P.l) f v
def result : Region → Mode
  | .early => field P (before P w K s t).f (before P w K s t).v
  | .inside => field P (center P w K s t).f (center P w K s t).v
  | .late => field P (after P w K s t).f (after P w K s t).v

theorem raw_eq (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) (x : ℝ) (hx : x < 0)
    (j : Region) (d : Bool) :
    selectEnd d (raw P w K s t p j) x = selectEnd d (result P w K s t j) x := by
  have e : selectEnd d (raw P w K s t p j) x = same P w K s p d x j -
      piece P t p (sideR K P.l d x) w.a w.b := by cases d <;> rfl
  rw [e,same_eval P w K s p hm hp d x hx j,sideR,single P t p K.hu hm _ w.ha w.hb hp]
  cases j <;> cases d <;>
    simp only [part,pick,selectEnd,result,field,rotateLeg,Bulk.logDeriv,before,center,after,
      freePair,midK,whole,cu,Bulk.Window.solve,InIn.left,InIn.right,InIn.combine,
      Cutoffs.window,Bool.false_eq_true,↓reduceIte] <;> ring
end MWZ.Original.Bridge.Raw
