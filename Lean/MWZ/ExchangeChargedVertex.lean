module
public import MWZ.ExchangeChargedRight
/-! Sum the SK label of the charged inner vertex before taking
the last-time boundary. This leaves a difference of the two sources
when the inner time is later than the outer one. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel

def vertex (p : Model) (k : ℝ) (a : Bool) (x : ℝ) (F : Bool → Wave) (y : ℝ) :=
  ∑ b : Bool, MWZ.sign b * (I * F b y) * line x y a b
    (heavy (BD.Schlafli.mode k p.m x) (BD.Schlafli.mode k p.m y))

def gapWave (U F G : Wave) := density U (fun y => F y - G y)
def span (U F G : Wave) (x : ℝ) := ∫ y in Ioc x 0, gapWave U F G y
def latePiece (U V F G : Wave) (x : ℝ) :=
  U x * (∫ y in (-1:ℝ)..x, density V F y) +
  V x * (span U F G x - ∫ y in (-1:ℝ)..x, density U G y)
def read (p : Model) (k : ℝ) (a : Bool) (x : ℝ) (F : Bool → Wave) (e : ℝ) :=
  ∫ y in Iic (0:ℝ), damping e |y| * (vertex p k a x F y / (y:ℂ)^4)
def hard (p : Model) (k : ℝ) (a : Bool) (F : Bool → Wave) (x : ℝ) :=
  limUnder pos0 (read p k a x F)

lemma vertex_before (p : Model) (k : ℝ) (a : Bool) (x : ℝ) (F : Bool → Wave)
    {y : ℝ} (hy : y≤x) :
    vertex p k a x F y / (y:ℂ)^4 =
    leftMode p a k x * density (rightMode p a k) (F a) y -
    rightMode p a k x * density (leftMode p a k) (F (!a)) y := by
  rcases hy.eq_or_lt with e|e
  · subst y
    cases a <;> simp [vertex,MWZ.sign,heavy_eq,leftMode,rightMode,
      QFT.InIn.propagator,density] <;> ring
  cases a <;> simp [vertex,MWZ.sign,heavy_eq,leftMode,rightMode,
      QFT.InIn.propagator,density,e] <;> ring

lemma vertex_after (p : Model) (k : ℝ) (a : Bool) (x : ℝ) (F : Bool → Wave)
    {y : ℝ} (hy : x<y) :
    vertex p k a x F y / (y:ℂ)^4 =
    rightMode p a k x * gapWave (leftMode p a k) (F a) (F (!a)) y := by
  cases a <;> simp [vertex,MWZ.sign,heavy_eq,leftMode,rightMode,
      QFT.InIn.propagator,density,gapWave,not_lt_of_ge hy.le] <;> ring
end MWZ.ExchangeCharged
