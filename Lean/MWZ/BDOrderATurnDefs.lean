module
public import MWZ.BDOrderAExplicit
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Window MWZ.Window.Split MWZ.Moving
set_option maxHeartbeats 800000

variable (p : Model) {j : Vec} (hj : 0<mag j) (q y a : Bool)

def turn (v : ℝ) (w : Cutoffs) :=
  localEdge w p hj q y a v w.b - localEdge w p hj q y false v w.b

def endPiece (v : ℝ) (w : Cutoffs) :=
  turn p hj q y a v w - localEdge w p hj q y a v w.a

def turned (v b : ℝ) :=
  limUnder atBot (fun T => Tilt.sampled (turn p hj q y a v) (T,b))

lemma flip_pos {j : Vec} (h : 0<mag j) : 0<mag (-j) := by rwa [mag_flip]

def realGap (v b : ℝ) :=
  (-(Moving.phase a * multiplier p)/(2*Δ v)) *
    ((turned p hj q true a v b + turned p hj q false a v b) +
     (turned p (flip_pos hj) q true a v b + turned p (flip_pos hj) q false a v b))

def upperLower (v : ℝ) (w : Cutoffs) :=
  (-(Moving.phase a * multiplier p)/(2*Δ v)) *
    ((endPiece p hj q true a v w + endPiece p hj q false a v w) +
     (endPiece p (flip_pos hj) q true a v w + endPiece p (flip_pos hj) q false a v w))

variable {v : ℝ}
theorem before_at (hv : v^2=p.m^2) (w : Cutoffs) (hw : w.a≤w.b) :
    MWZ.Local.fp p (-j) j q w a v =
      flatPart w p (mag j) q a v + localCT p j q a v w + upperLower p hj q a v w := by
  have e := mag_flip j
  have z : mag (-j+j)=0 := by simp [mag,scalar]
  change rawAt w p (-j) j q a v + (localCT p j q a v w - common p (-j) j q a v w) = _
  rw [branch_exact w p hw hj e q a hv,physical_eq w p q a v hj e,finite_part w p hj q a v]
  simp only [Split.correction,z,ofReal_zero,zero_pow (by decide : 2≠0),zero_div,zero_mul,mul_zero,
    intervalIntegral.integral_zero,edgePart,oneSide,dite_eq_left hj,dite_eq_left (flip_pos hj),
    common,Moving.last,Moving.phase,pinch,endpoints,upperLower,endPiece,turn]
  ring
end MWZ.BDOrderA.Native
