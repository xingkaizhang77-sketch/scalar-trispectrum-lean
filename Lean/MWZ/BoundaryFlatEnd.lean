module
public import MWZ.BoundaryFlatCap
/-! Exact finite real-tilted terminal difference, including both data of the wave and the derivative-vertex surface. -/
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

def upper (p : Model) (j : Vec) (q y a : Bool) (v θ : ℝ) (w : Cutoffs) :=
  surface (sloped w θ) p j q y a v (LogPlane.edge w.b)

def piece (p : Model) (j : Vec) (q y a : Bool) (v θ : ℝ) (w : Cutoffs) :=
  upper p j q y a v θ w - upper p j q y false v θ w - lower p j q y a v θ w

def turnArc (p : Model) (j : Vec) (q y a b : Bool) (v θ t T : ℝ) :=
  BDOrderA.flux a j (S v) (Ray.bad b (mag j) p.m) (LogPlane.edge t) *
    Cap.arc p j q y b θ T

lemma tip (p : Model) (j : Vec) (q y a b : Bool) (v θ : ℝ) (hw : w.a<w.b) :
    let L (g : Path w) := BDOrderA.line g a b (mag j) p.m (LogPlane.mix p b 0 q j y)
    let W (g : Path w) := BDOrderA.flux a j (S v) (L g) (LogPlane.edge w.b)
    W (sloped w θ) - W (straight w) = turnArc p j q y a b v θ w.b w.a := by
  let F := LogPlane.mix p b 0 q j y
  have bit (g : Path w) (e : g.z a w.b = LogPlane.edge w.b) :
      BDOrderA.flux a j (S v) (BDOrderA.line g a b (mag j) p.m F) (LogPlane.edge w.b) =
      BDOrderA.flux a j (S v) (Ray.bad b (mag j) p.m) (LogPlane.edge w.b) *
        Switching.endIntegral g b (mag j) p.m F := by
    rw [←e,BDOrderA.flux,BDOrderA.line, (Switching.terminal g a b _ _ hw.le F).1,
      (Switching.terminal g a b _ _ hw.le F).2,BDOrderA.flux]
    ring
  dsimp only
  rw [bit _ (endPoint w θ a),bit _ (by rfl),← mul_sub,turnArc,←Cap.delta hw]

lemma fluxSum (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v : ℝ) (z : ℂ) :
    let L (b : Bool) := BDOrderA.line g a b (mag j) p.m (LogPlane.mix p b 0 q j y)
    BDOrderA.flux a j (S v) (BDOrderA.mixed g p j q y a) z =
      BDOrderA.flux a j (S v) (L true) z + BDOrderA.flux a j (S v) (L false) z := by
  have d (b) := (BDOrderA.line_diff g a b (mag j) p.m (LogPlane.mix p b 0 q j y) z).hasDerivAt
  dsimp only
  rw [BDOrderA.flux,show deriv (BDOrderA.mixed g p j q y a) z = _ from ((d true).add (d false)).deriv]
  simp only [BDOrderA.flux,BDOrderA.mixed]
  ring

lemma upper_eq (p : Model) (hj : 0<mag j) (q y a : Bool) (v θ : ℝ) (hw : w.a<w.b) :
    upper p j q y a v θ w - Split.localEdge w p hj q y a v w.b =
      turnArc p j q y a true v θ w.b w.a + turnArc p j q y a false v θ w.b w.a := by
  rw [upper,←realFace p hj q y a v hw _ (right_mem_Icc.mpr hw.le),surface,surface,
    fluxSum,fluxSum,←tip p j q y a true v θ hw,←tip p j q y a false v θ hw]
  ring

lemma turn_zero (p : Model) (hj : 0<mag j) (q y a : Bool) (v : ℝ)
    (hθ : θ∈Ioc (0:ℝ) 1) (t : ℝ) :
    Tendsto (fun T => turnArc p j q y a true v θ t T + turnArc p j q y a false v θ t T)
      atBot (𝓝 0) := by
  have m (b) := (Cap.vanish p q y b hj hθ).const_mul
    (BDOrderA.flux a j (S v) (Ray.bad b (mag j) p.m) (LogPlane.edge t))
  simpa only [mul_zero,zero_add,turnArc] using (m true).add (m false)

lemma terminal (p : Model) (hj : 0<mag j) (q y a : Bool) (v : ℝ) :
    ∀ᶠ θ in pos0, ∀ t, t<0 → Tendsto (fun T =>
      Tilt.sampled (piece p j q y a v θ) (T,t) - Tilt.sampled (Native.turn p hj q y a v) (T,t))
        atBot (𝓝 0) := by
  filter_upwards [noPast p q y a v hj,Ioc_mem_nhdsGT one_pos] with θ h hθ
  intro t ht
  have k := ((turn_zero p hj q y a v hθ t).sub (turn_zero p hj q y false v hθ t)).sub (h t ht)
  simp only [sub_zero] at k
  apply k.congr'
  filter_upwards [eventually_lt_atBot t] with T hT
  let w : Cutoffs := ⟨T,t,hT.trans ht,ht⟩
  simp only [Tilt.sampled,dite_eq_left (And.intro (hT.trans ht) ht),piece,Native.turn]
  have r (b) := upper_eq (w:=w) p hj q y b v θ hT
  dsimp [w] at r
  rw [←r a,←r false]
  ring

end MWZ.BoundaryFlat
