module
public import MWZ.BoundaryFlatGrade
/-! Decay of the actual Green and derivative-mixing surfaces at the two oppositely tilted initial endpoints. -/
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

def bulk (p : Model) (j : Vec) (a : Bool) (v : ℝ) :=
  BDOrderA.flux a j (S v) (Ray.good a (mag j) p.m)

lemma bulkGrade (p : Model) (a : Bool) (v : ℝ) (hj : 0<mag j) :
    Grade a (bulk p j a v) (-mag j) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have g := (modes hj hm a).1
  have d := logVel a hj hm
  have h := timePower a (Δ v)
  have k := lightGrade a false hj
  have f := ((h.scale (Δ v)).mul k).add (h.mul (lightGrade a true hj).time)
  have r := (most a).mul ((g.mul f).sub (d.mul (h.mul k)))
  simp only [zero_add] at r
  apply r.congr
  intro z
  rw [bulk,BDOrderA.flux,(dS v z).deriv,S,BDOrderA.slope]
  ring

def leaf (p : Model) (j : Vec) (q y a b : Bool) (z : ℂ) :=
  (LogPlane.mix p b 0 q j y).f z * Ray.bad a (mag j) p.m z

lemma leafGrade (p : Model) (q y a b : Bool) (hj : 0<mag j) :
    Grade b (prim (leaf p j q y a b)) 0 := by
  have h := ((srcGrade p q y b hj).mul (oppositeGrade p a b hj)).primitive_bound
  rw [neg_add_cancel,max_self] at h
  exact h

def pastTerm (p : Model) (j : Vec) (q y a b : Bool) (v θ t x : ℝ) :=
  bulk p j a v (pt a x θ) * (prim (leaf p j q y a b) (LogPlane.edge t) -
     prim (leaf p j q y a b) (pt b x θ))

lemma eachPast (p : Model) (q y a b : Bool) (v : ℝ) (hj : 0<mag j) :
    ∀ᶠ θ in pos0, ∀ t, Tendsto (pastTerm p j q y a b v θ t) atTop (𝓝 0) := by
  have h := bulkGrade p a v hj
  filter_upwards [prod_vanish h (fixed b 1) (neg_lt_zero.mpr hj),
    prod_vanish h (leafGrade p q y a b hj) (neg_lt_zero.mpr hj)] with θ r s
  simp only [mul_one] at r
  intro t
  have k := (r.mul_const (prim (leaf p j q y a b) (LogPlane.edge t))).sub s
  rw [zero_mul,sub_zero] at k
  unfold pastTerm
  simpa only [mul_sub] using k

lemma eachStart (g : Path w) (p : Model) (j : Vec) (q y a b : Bool) :
    BDOrderA.line g a b (mag j) p.m (LogPlane.mix p b 0 q j y) (g.z a w.a) =
      Ray.good a (mag j) p.m (g.z a w.a) *
       (prim (leaf p j q y a b) (g.z b w.b) - prim (leaf p j q y a b) (g.z b w.a)) := by
  unfold leaf
  cases a <;> cases b <;> simp only [BDOrderA.line,answer,part,QFT.InIn.propagator,
    Ray.bad,Ray.good,Bool.false_eq_true,ite_false,ite_true] <;> ring

lemma start_eq (hw : w.a<w.b) (p : Model) (j : Vec) (q y a : Bool) (v θ : ℝ) :
    surface (sloped w θ) p j q y a v ((sloped w θ).z a w.a) =
      pastTerm p j q y a true v θ w.b (Real.log (-w.a)) +
      pastTerm p j q y a false v θ w.b (Real.log (-w.a)) -
       (if y then Split.srcCoef p q y/2 * polynomial p j q a v (pt a (Real.log (-w.a)) θ) else 0) := by
  let g := sloped w θ
  let L (b : Bool) := BDOrderA.line g a b (mag j) p.m (LogPlane.mix p b 0 q j y)
  have d (b) := (BDOrderA.line_diff g a b (mag j) p.m (LogPlane.mix p b 0 q j y) (g.z a w.a)).hasDerivAt
  have m : deriv (mixed g p j q y a) (g.z a w.a) =
      deriv (L true) (g.z a w.a) + deriv (L false) (g.z a w.a) :=
    ((d true).add (d false)).deriv
  have e (b : Bool) : deriv (L b) (g.z a w.a) = deriv (Ray.good a (mag j) p.m) (g.z a w.a) *
      (prim (leaf p j q y a b) (g.z b w.b) - prim (leaf p j q y a b) (g.z b w.a)) :=
    Switching.early g a b _ _ (LogPlane.mix p b 0 q j y).diff
  rw [surface,BDOrderA.flux,m,e,e,BDOrderA.mixed,eachStart,eachStart]
  simp only [g,startPoint hw,endPoint,pastTerm,bulk,BDOrderA.flux]
  ring

def lower (p : Model) (j : Vec) (q y a : Bool) (v θ : ℝ) (w : Cutoffs) :=
  surface (sloped w θ) p j q y a v ((sloped w θ).z a w.a)

lemma noPast (p : Model) (q y a : Bool) (v : ℝ) (hj : 0<mag j) :
    ∀ᶠ θ in pos0, ∀ t, t<0 → Tendsto (fun T => Tilt.sampled (lower p j q y a v θ) (T,t))
      atBot (𝓝 0) := by
  filter_upwards [eachPast p q y a true v hj,eachPast p q y a false v hj,
    prod_vanish (polyGrade p q a v hj) (fixed a 1) (by linarith)] with θ d e h
  simp only [mul_one] at h
  have s : Tendsto (fun x => if y then Split.srcCoef p q y/2 *
      polynomial p j q a v (pt a x θ) else 0) atTop (𝓝 0) := by
    split
    · simpa using h.const_mul (Split.srcCoef p q y/2)
    exact tendsto_const_nhds
  intro t ht
  have b := (((d t).add (e t)).sub s).comp early_log
  rw [zero_add,sub_zero] at b
  apply b.congr'
  filter_upwards [eventually_lt_atBot t] with T hT
  simp only [Function.comp_apply,Tilt.sampled,dite_eq_left (And.intro (hT.trans ht) ht),lower]
  exact (start_eq (w:=⟨T,t,hT.trans ht,ht⟩) hT p j q y a v θ).symm

end MWZ.BoundaryFlat
