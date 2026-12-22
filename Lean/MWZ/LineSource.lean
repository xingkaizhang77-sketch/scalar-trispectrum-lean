module
public import MWZ.SpectrumPaper
public import Clock.SoftRetardedGlobal
/-! Contract both physical soft mixings on the same finite SK window.
The soft vector need not coincide with either hard vector. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded
variable (w : Cutoffs) (p : Model) {j : Vec} (hj : 0 < mag j)
  (a b : Bool) {t : ℝ}

def both (k : ℝ) (b : Bool) :=
  total k p.l p.m p.c (Dyson.branchSign b) (Dyson.branch_sq b)
def pref := (p.α:ℂ)/p.Λ

lemma sources (k : ℝ) :
    Split.source p k false false b + Split.source p k false true b =
      pref p • both p k b := by
  funext x
  simp [Split.source,srcCoef,Window.charge,Split.freq,both,SoftRetarded.total,map_ofNat,SoftRetarded.source,χ,
    Model.BG,pref,Dyson.leg]
  ring

def rawVertex (j : Vec) (q b : Bool) (x : ℝ) :=
  ins p (.mixing q false) b x * Window.external j false b x +
  ins p (.mixing q true) b x * Window.external j true b x

def rawIntegral (j : Vec) (q a b : Bool) (t : ℝ) :=
  ∫ x, rawVertex p j q b x * prop p j ![a,b] ![t,x] 0 1 ∂window w

def lineAt (j : Vec) (q a : Bool) (t : ℝ) :=
  rawIntegral w p j q a true t + rawIntegral w p j q a false t

lemma substitute (t : ℝ) :
    rawIntegral w p j false a b t =
      pref p * (MWZ.sign b * Dyson.insertion w (vacuumAt p hj) a b t (both p (mag j) b)) := by
  unfold rawIntegral Dyson.insertion
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Dyson.conformal w).support] with x hx
  have u : x < 0 := (Dyson.conformal w).negative x hx
  rw [rawVertex,as_source p hj false false b u,as_source p hj false true b u,← mul_add,← mul_add,
    ← Pi.add_apply,sources,Pi.smul_apply,smul_eq_mul]
  change _ * MWZ.line t x a b (MWZ.heavy ((vacuumAt p hj).u t) ((vacuumAt p hj).u x)) = _
  ring

def orderedAt (t : ℝ) :=
  let V := (vacuumAt p hj).kernel
  let f := both p (mag j)
  if a then plus V w.a w.b (f true) (f false) t else minus V w.a w.b (f true) (f false) t

theorem ordered (ht : t ∈ Icc w.a w.b) :
    lineAt w p j false a t = pref p * orderedAt w p hj a t := by
  have f (r : Bool) : Bulk.Reg (both p (mag j) r) := source_reg _ _ _ _
  have g := Dyson.contour_solve w (vacuumAt p hj) 0 ht (f true) (f false)
  have k := from_ordered (vacuumAt p hj).kernel (w.window 0 p.m) (f true) (f false)
  rw [lineAt,substitute w p hj a true,substitute w p hj a false,
    show MWZ.sign true = 1 by rfl,show MWZ.sign false = -1 by rfl,← mul_add,one_mul,
    neg_one_mul,← sub_eq_add_neg]
  cases a
  · exact congrArg (fun z => pref p * z) (g.2.trans (congrFun k.2 t))
  · exact congrArg (fun z => pref p * z) (g.1.trans (congrFun k.1 t))
end MWZ.External
