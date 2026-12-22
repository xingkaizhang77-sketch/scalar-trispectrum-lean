module
public import MWZ.BDOrderBCPhysical
/-! Finite observation time on a soft SK mixing line. The quantity
miss below is removed minus finite, before normalization by softScale. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

def delta (p : Model) (k : ℝ) (y : ℝ) : ℂ :=
  External.both p k true y - External.both p k false y

def pastMode (p : Model) (k : ℝ) (a : Bool) (y : ℝ) : ℂ :=
  if a then BD.Schlafli.mode k p.m y else I * conj (BD.Schlafli.mode k p.m y)

def tail (p : Model) (k : ℝ) (a : Bool) (b : ℝ) :=
  ∫ y in b..0, InIn.density (pastMode p k a) (delta p k) y

def miss (p : Model) (k : ℝ) (a : Bool) (b x : ℝ) :=
  rightMode p a k x * tail p k a b
def correction (p : Model) (k : ℝ) (a : Bool) (b x : ℝ) :=
  miss p k a b x / External.softScale p k

def finite (p : Model) (i : Vec) (a : Bool) (b x : ℝ) :=
  limUnder atBot (fun T => Tilt.sampled (fun w => lineAt w p i false a x) (T,b))

def centeredAt (p : Model) (i : Vec) (a : Bool) (b x : ℝ) :=
  (finite p i a b x - External.particular p (mag i) x) / External.softScale p (mag i) / pref p

lemma past_mode (p : Model) (k : ℝ) (a : Bool) :
    pastMode p k a = rightMode p (!a) k := by cases a <;> rfl

lemma delta_reg (p : Model) (k : ℝ) : Bulk.Reg (delta p k) :=
  (source_reg _ _ _ _).sub (source_reg _ _ _ _)

end MWZ.CommonBC
