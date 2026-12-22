module
public import MWZ.QuarticRead
/-! The later vertex has only the plain contact coupling. Match its Abel integral to the open endpoint theorem. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed MWZ.OpenEnd Clock.InIn
variable (p : Model) (a : Bool) (v : ℝ) (W : Cutoffs) {j : Vec} (hj : mag j=1)

/-- Auxiliary parameters isolate the nonderivative contact in the existing
three-monomial integral. They never enter the physical mixed line. -/
def plain (p : Model) : Model :=
  ⟨p.α,p.Λ,1,p.l,p.M2+(1-p.c)*p.l^2,p.scale_pos,by simpa using p.principal⟩

lemma single (F : Times 1 → ℂ) :
    (∫ y, F y ∂Window.base (Span.past W.b) 1) =
    ∫ t in Iic W.b, Bulk.power (-4) t * F ![t] := by
  have g : (fun y : Times 1 => F ![y 0]) = F := by
    funext y
    congr 1
    ext j
    fin_cases j
    rfl
  have m : (∫ y : Times 1, F ![y 0] ∂Window.base (Span.past W.b) 1) =
      ∫ t, F ![t] ∂Span.past W.b :=
    (measurePreserving_piUnique (X:=fun _ : Fin 1 => ℝ) (fun _ => Span.past W.b)).integral_comp'
      (fun t => F ![t])
  rw [g] at m
  rw [m,Span.past,integral_withDensity_eq_integral_toReal_smul (by unfold Dyson.scale; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp [Bulk.power,cpow_neg,Dyson.scale,div_eq_mul_inv]
  exact .inl (by rw [← inv_neg,inv_pow])

lemma sw (e : ℝ) (ht : t<0) : Tilt.switch e ![t] = damp e t := by
  simp [Tilt.switch,Tilt.length,Real.norm_eq_abs,abs_of_neg ht,damp,←ofReal_mul]

lemma no_grad (j : Vec) (y : Bool) (e : ℝ) :
    pole v a W (Split.direct (plain p) (-j) j true (some y)) e = 0 := by
  simp [pole,OpenEnd.one,Tilt.tilt,Split.direct,ins,Window.factor,Window.charge,plain]

lemma unit (p : Model) (v : ℝ) : Arm.homogeneous p 1 false v = A p v := by
  simp [Arm.homogeneous,A,External.pref]

include hj
lemma env_eq (e : ℝ) (ht : t<0) :
    damp e t * env p a v t =
    Fields.shiftAt p 1 (-v) * (Bulk.power (-4) t *
      OpenEnd.one e (Split.direct (plain p) (-j) j true none) v a ![t]) := by
  have nj := (neg_mag j).trans hj
  simp only [OpenEnd.one,Tilt.tilt,sw e ht,Split.direct,timeFlag,Matrix.cons_val_zero,
    show (none == some false) = false by rfl,
    Attach.light _ (hj.trans_gt one_pos), Attach.light _ (nj.trans_gt one_pos),hj,nj,
    Fields.shiftAt,neg_neg,unit,env,weight,C,H,L,ofReal_one,one_pow,one_mul,N,
    ins,Window.factor,Window.charge,ite_true,plain,Link.phase_eq _ _ ht,Moving.phase]
  ring

lemma pole_eq (e : ℝ) :
    val e W.b (env p a v) = Fields.shiftAt p 1 (-v) *
      ∑ z : Option Bool, pole v a W (Split.direct (plain p) (-j) j true z) e := by
  rw [Fintype.sum_option,Fintype.sum_bool,no_grad,no_grad,zero_add,add_zero]
  rw [pole,single,←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun _ h =>
    env_eq p a v hj e ((mem_Iic.mp h).trans_lt W.hb)
end MWZ.Quartic
