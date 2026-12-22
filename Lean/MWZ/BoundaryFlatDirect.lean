module
public import MWZ.BoundaryFlatEnd
/-! Identity of the direct Wick and reduced densities on the log plane. The counterterm belongs to the combined expression. -/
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

open MWZ.Window.Split (plainCoef gradCoef mul_phase)
def weightC (p : Model) (q a : Bool) (v : ℝ) :=
  2 * Moving.phase a * Split.multiplier p * pinch (Δ v)
    (Split.coefficient p q true v + Split.coefficient p q false v)

def bare (p : Model) (j : Vec) (q a : Bool) (v : ℝ) :=
  vol (Native.extend (Native.directFn p (-j) j q a v))

def simple (p : Model) (j : Vec) (q a : Bool) (v : ℝ) :=
  vol (Native.extend (fun t => Moving.phase a * Split.scaled p (mag j) q a v t))

lemma bare_der (p : Model) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Differentiable ℂ (bare p j q a v) :=
  (Native.lifting (Native.direct_grade p (Native.flip_pos hj) hj q a v)).grade.time.diff

lemma simple_der (p : Model) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Differentiable ℂ (simple p j q a v) :=
  (Native.lifting (Native.flat_grade p hj q a v)).grade.time.diff

lemma realBare (p : Model) {i : Vec} (hi : 0<mag i) (hj : 0<mag j) (q a : Bool)
    (v : ℝ) {t : ℝ} (ht : t<0) :
    Native.directFn p i j q a v t = Native.polynomial p q a v (mag i) (mag j)
      (plainCoef p) (gradCoef p q) (scalar i j) t := by
  have h := Dyson.external_eq (fun _ => mag i) (i := 0) hi a t
  have d := Dyson.slope_eq (fun _ => mag i) (i := 0) hi a ht
  have h' := Dyson.external_eq (fun _ => mag j) (i := 0) hj a t
  have d' := Dyson.slope_eq (fun _ => mag j) (i := 0) hj a ht
  have cw : Window.charge q (-↑p.α/(2*(p.Λ:ℂ)^2)) = -↑p.α/(2*(p.Λ:ℂ)^2) := by
    cases q <;> simp [Window.charge,map_ofNat]
  simp only [Native.polynomial,Native.directFn,General.directFn,Split.mono,Split.direct,Matrix.cons_val_zero,
    ins,Window.factor,mul_phase p _ _ ht,cw,Window.external,show timeFlag none = false by rfl,
    show timeFlag (some false) = true by rfl,show timeFlag (some true) = false by rfl,
    Bool.false_eq_true,ite_false,ite_true,h,d,h',d',plainCoef,gradCoef,fac,
    Bulk.cross,InIn.contraction,Moving.phase]
  ring


theorem dens (p : Model) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    simple p j q a v = (fun z => bare p j q a v z + weightC p q a v*polynomial p j q a v z) := by
  apply Native.unicity (W:=fun t => simple p j q a v (LogPlane.edge t))
    ⟨simple_der p hj q a v,fun _ _ => rfl⟩
  refine ⟨(bare_der p hj q a v).add ((polyGrade p q a v hj).diff.const_mul _),?_⟩
  intro t ht
  have dot : scalar (-j) j = -mag j^2 := by rw [mag_square]; simp [scalar,Finset.sum_neg_distrib]
  have n := ofReal_ne_zero.mpr ht.ne
  simp only [simple,bare,BDOrderBC.vol,edge_eta ht]
  rw [
     (Native.lifting (Native.direct_grade p (Native.flip_pos hj) hj q a v)).real t ht,
     (Native.lifting (Native.flat_grade p hj q a v)).real t ht,
     realBare p (Native.flip_pos hj) hj q a v ht,dot,mag_flip]
  unfold Split.scaled
  rw [←Ray.physical_density (Split.endpoint p q v) (Split.freq p q) v rfl hj ht a]
  simp only [Native.polynomial,polynomial,S,volumeZ,edge_eta ht,
    Switching.power_real _ ht,(Switching.K_real a hj ht).1,Ray.current,Split.endpoint,
    weightC,ofReal_neg,ofReal_pow]
  field_simp
  ring

lemma separate (g : Path w) (hw : w.a≤w.b) (p : Model) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    trace g a (simple p j q a v) = trace g a (bare p j q a v) +
      weightC p q a v*trace g a (polynomial p j q a v) := by
  have u : uIcc w.a w.b ⊆ Icc w.a w.b := by rw [uIcc_of_le hw]
  rw [dens p hj q a v,trace,trace,trace,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (g.regular a (bare_der p hj q a v) u)
      ((g.regular a (polyGrade p q a v hj).diff u).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma flatTrace (p : Model) (hj : 0<mag j) (q a : Bool) (v θ : ℝ) (hw : w.a<w.b) :
    trace (sloped w θ) a (simple p j q a v) + Moving.localCT p j q a v w =
      Native.flat p j q a v θ (w.a,w.b) := by
  rw [trace_eq _ a hw.le (simple_der p hj q a v),endPoint,startPoint hw,Native.flat]
  rw [contour_eq (simple_der p hj q a v)]
  rfl

end MWZ.BoundaryFlat
