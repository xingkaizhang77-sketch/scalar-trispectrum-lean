module
public import MWZ.BoundaryFlatDirect
/-! The raw arm uses the continued direct density, both ordered contours, both mixing sources and the real closing subtraction. No switch occurs on the complex path. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
open MWZ.BDOrderBC MWZ.Spectrum
variable {w : Cutoffs} {p : Model} {j : Vec} {k m v θ : ℝ}

def mixAt (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v : ℝ) :=
  trace g a (vertex g p j q y a v) -
    pinch (Δ v) (surface g p j q y false v (LogPlane.edge w.b))

def armAt (g : Path w) (p : Model) (j : Vec) (q a : Bool) (v : ℝ) :=
  trace g a (bare p j q a v) +
    Moving.phase a * Split.multiplier p *
      ((mixAt g p j q true a v + mixAt g p j q false a v) +
       (mixAt g p (-j) q true a v + mixAt g p (-j) q false a v)) +
    Moving.localCT p j q a v w

def raw (p : Model) (j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ =>
  Tilt.sampled (fun w => armAt (sloped w θ) p j q a v)

def correction (p : Model) (j : Vec) (q a : Bool) (v θ : ℝ) (w : Cutoffs) :=
  (-(Moving.phase a * Split.multiplier p)/(2*Δ v)) *
    ((piece p j q true a v θ w + piece p j q false a v θ w) +
     (piece p (-j) q true a v θ w + piece p (-j) q false a v θ w))

lemma group (p : Model) (hj : 0<mag j) (q y a : Bool) (hv : v^2=p.m^2) (θ : ℝ)
    (hw : w.a<w.b) :
    mixAt (sloped w θ) p j q y a v =
      pinch (Δ v) (Split.coefficient p q y v *
        trace (sloped w θ) a (polynomial p j q a v) + piece p j q y a v θ w) := by
  rw [mixAt,reduce _ p q y a hj hv hw.le,endPoint,piece,upper,upper,lower,pinch,pinch,pinch]
  ring

theorem raw_eq (p : Model) (hj : 0<mag j) (q a : Bool) (hv : v^2=p.m^2) (θ : ℝ)
    (hw : w.a<w.b) :
    armAt (sloped w θ) p j q a v =
      Native.flat p j q a v θ (w.a,w.b) + correction p j q a v θ w := by
  have eq : polynomial p (-j) q a v = polynomial p j q a v := by
    funext z
    simp only [polynomial,lamp,mag_flip]
  rw [armAt,group p hj q true a hv _ hw,group p hj q false a hv _ hw,
    group p (Native.flip_pos hj) q true a hv _ hw,group p (Native.flip_pos hj) q false a hv _ hw,
    eq,←flatTrace p hj q a v θ hw,separate _ hw.le p hj,weightC,correction]
  simp only [pinch]
  ring

lemma sameReal (w : Cutoffs) : sloped w 0 = straight w := by
  simp [sloped,Sector.ray,straight,dir]

lemma realPart (p : Model) (hj : 0<mag j) (q y a : Bool) (v : ℝ) (hw : w.a<w.b) :
    piece p j q y a v 0 w = Native.endPiece p hj q y a v w := by
  rw [piece,upper,upper,lower,sameReal,Native.endPiece,Native.turn]
  rw [realFace p hj q y a v hw _ (right_mem_Icc.mpr hw.le),
      realFace p hj q y false v hw _ (right_mem_Icc.mpr hw.le)]
  exact congrArg (_ - ·) (realFace p hj q y a v hw _ (left_mem_Icc.mpr hw.le))

lemma flatReal (p : Model) (hj : 0<mag j) (q a : Bool) (v : ℝ) (w : Cutoffs) :
    Native.flat p j q a v 0 (w.a,w.b) =
    Split.flatPart w p (mag j) q a v + Moving.localCT p j q a v w := by
  rw [Native.flat,contour_eq (simple_der p hj q a v),pt_zero,←Orders.total_flat p q a v j w,
    Orders.total,intervalIntegral.integral_comp_neg
      (fun t => Moving.phase a * Split.scaled p (mag j) q a v t),neg_neg,neg_neg]
  congr 1
  symm
  apply BDOrderBC.real_eq w.ha w.hb (simple_der p hj q a v)
  intro x hx
  rw [simple,BDOrderBC.vol,edge_eta hx,(Native.lifting (Native.flat_grade p hj q a v)).real x hx]

/-- At zero tilt, even *before* any limit, this is the original two-vertex arm. -/
theorem realAt (p : Model) (hj : 0<mag j) (q a : Bool) (hv : v^2=p.m^2) (hw : w.a<w.b) :
    armAt (straight w) p j q a v = MWZ.Local.fp p (-j) j q w a v := by
  rw [←sameReal w,raw_eq p hj q a hv 0 hw,flatReal p hj,
    Native.before_at p hj q a hv w hw.le,correction,Native.upperLower,
    realPart p hj q true a v hw,realPart p hj q false a v hw,
    realPart p (Native.flip_pos hj) q true a v hw,realPart p (Native.flip_pos hj) q false a v hw]
end MWZ.BoundaryFlat
