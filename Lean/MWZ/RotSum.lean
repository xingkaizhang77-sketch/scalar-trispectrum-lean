module
public import MWZ.RotTree
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



/-- The last vertex is on the exponential source. After singling out
a leg in the SK difference, all 2³ assignments of the remaining legs are
needed. The first term is precisely the pure inflaton contact vertex.
The s's specify the untouched light factors in the telescoping difference. -/
def charged (S : Setup) (l : ℝ) (q : ℂ) (i j k : Vec) (s t u : Bool) : E 0 :=
  let X := ext i s
  let Y := ext j t
  let Z := ext k u
  let T := ((bare S l).eval.mul X |>.mul Y |>.mul Z).scale ((-q)^4)
    |>.add (((arm1 S l q i).eval.mul Y |>.mul Z).scale ((-q)^3))
    |>.add (((arm1 S l q j).eval.mul X |>.mul Z).scale ((-q)^3))
    |>.add (((arm1 S l q k).eval.mul X |>.mul Y).scale ((-q)^3))
    |>.add (((arm2 S l q i j).eval.mul Z).scale ((-q)^2))
    |>.add (((arm2 S l q i k).eval.mul Y).scale ((-q)^2))
    |>.add (((arm2 S l q j k).eval.mul X).scale ((-q)^2))
    |>.add ((arm3 S l q i j k).eval.scale (-q))
  T.withZero (by ring)

/-- Current at the last vertex. The remaining legs are distributed
between the two oppositely charged heavy lines, including backgrounds. -/
def mid (S : Setup) (l : ℝ) (q : ℂ) (i j k : Vec) : E 0 :=
  let T := (bare S l).eval.mul (arm3 S (-l) (-q) i j k).eval
    |>.add ((arm1 S l q i).eval.mul (arm2 S (-l) (-q) j k).eval)
    |>.add ((arm1 S l q j).eval.mul (arm2 S (-l) (-q) i k).eval)
    |>.add ((arm1 S l q k).eval.mul (arm2 S (-l) (-q) i j).eval)
    |>.add ((arm2 S l q i j).eval.mul (arm1 S (-l) (-q) k).eval)
    |>.add ((arm2 S l q i k).eval.mul (arm1 S (-l) (-q) j).eval)
    |>.add ((arm2 S l q j k).eval.mul (arm1 S (-l) (-q) i).eval)
    |>.add ((arm3 S l q i j k).eval.mul (bare S (-l)).eval)
  T.withZero (by ring)

/-- Two derivatives at the last vertex. -/
def mid2 (S : Setup) (l : ℝ) (q : ℂ) (i j : Vec) : E 0 :=
  let T := (bare S l).eval.mul (arm2 S (-l) (-q) i j).eval
    |>.add ((arm1 S l q i).eval.mul (arm1 S (-l) (-q) j).eval)
    |>.add ((arm1 S l q j).eval.mul (arm1 S (-l) (-q) i).eval)
    |>.add ((arm2 S l q i j).eval.mul (bare S (-l)).eval)
  T.withZero (by ring)

/-- Numerator before the common scale factor a⁴. -/
structure N4 where
  f : Wave
  reg : Reg f
  est : f =O[future] fun t => t^4

def N4.add (f g : N4) : N4 :=
  ⟨fun t => f.f t+g.f t,f.reg.add g.reg,f.est.add g.est⟩
def N4.scale (f : N4) (z : ℂ) : N4 :=
  ⟨fun t => z*f.f t, f.reg.const_mul z, f.est.const_mul_left z⟩
def joinLast {f : Wave} (r : Reg f) (h : Cubic f) (u : E 0) : N4 :=
  ⟨fun t => f t*u.f t, r.mul u.reg, by
    unfold Cubic at h
    simpa only [show ∀ t : ℝ, t^3*t=t^4 from fun t => (pow_succ t 3).symm]
      using h.mul (edge_zero.mp u.edge)⟩
lemma gap_reg (p : ℝ) : Reg (gap p) := (leg p true).reg.sub (leg p false).reg
lemma vgap_reg (p : ℝ) : Reg (vgap p) := (speed p true).reg.sub (speed p false).reg

def lastOne (S : Setup) (a i j k : Vec) (s t u : Bool) : N4 :=
  joinLast (gap_reg (mag a)) (gap_cube _) (charged S S.l (-I) i j k s t u)
    |>.add (joinLast (gap_reg (mag a)) (gap_cube _) (charged S (-S.l) I i j k s t u))
    |>.add ((joinLast (vgap_reg (mag a)) (vgap_cube _) (mid S S.l (-I) i j k)).scale (current S))

lemma cubicTimes {f g : Wave} (hf : Cubic f) (hg : bounded g) : Cubic (fun x => f x*g x) := by
  unfold Cubic at *
  simpa using hf.mul hg

def ggap (p q : Vec) : Wave := fun t => (gradient p q true).f t - (gradient p q false).f t
lemma ggap_cube (p q : Vec) : Cubic (ggap p q) := by
  have a := cubicTimes (vgap_cube (mag p)) (speed (mag q) true).bd
  have b := cubicTimes (vgap_cube (mag q)) (speed (mag p) false).bd
  have c := cubicTimes (cubicTimes (gap_cube (mag p)) (leg (mag q) true).bd) tSquare.bd
  have d := cubicTimes (cubicTimes (gap_cube (mag q)) (leg (mag p) false).bd) tSquare.bd
  unfold Cubic at *
  apply ((a.add b).neg_left.add ((c.add d).const_mul_left (-(scalar p q:ℂ)))).congr_left
  intro t
  simp only [ggap,gradient,Q.sum0,Q.fac,Q.insert,W.times,fixed,vgap,gap]
  ring

def lastTwo (S : Setup) (p q i j : Vec) : N4 :=
  let h : Reg (ggap p q) := (gradient p q true).reg.sub (gradient p q false).reg
  (joinLast h (ggap_cube p q) (mid2 S S.l (-I) i j)).scale (pair S)

/-- All four choices of the differenced field, with the earlier labels on
the + branch and the later labels on the - branch. Six unordered pairs for
the differentiated vertex. Each placement is counted once. -/
def allTrees (S : Setup) (p q r s : Vec) : N4 :=
  lastOne S p q r s false false false
    |>.add (lastOne S q p r s true false false)
    |>.add (lastOne S r p q s true true false)
    |>.add (lastOne S s p q r true true true)
    |>.add (lastTwo S p q r s)
    |>.add (lastTwo S p r q s)
    |>.add (lastTwo S p s q r)
    |>.add (lastTwo S q r p s)
    |>.add (lastTwo S q s p r)
    |>.add (lastTwo S r s p q)

theorem numerator_order (S : Setup) (p q r s : Vec) :
    (allTrees S p q r s).f =O[future] fun t => t^4 := (allTrees S p q r s).est
end MWZ.Late
