module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MWZ.LogPlaneReal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The same BD modes on the real edge, including both orientations. The negative-frequency factor is continued independently, so no conjugation acts on the complex integration variable. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open Clock.BD.Schlafli
def time (x : ℝ) := -Real.exp x
def eta (w : ℂ) := -exp w
def V (k m : ℝ) (w : ℂ) := ((k:ℂ)*eta w)^2 + Δ m * (3-Δ m)
def dataAt (u du : Wave) (x : ℝ) : State := (u (time x), (time x:ℂ)*du (time x))

lemma negative (x : ℝ) : time x < 0 := neg_lt_zero.mpr (Real.exp_pos _)
lemma eta_time (x : ℝ) : eta x = time x := by simp [eta,time]
lemma entire_V (k m : ℝ) : Differentiable ℂ (V k m) := by unfold V eta; fun_prop
lemma data_deriv {u du : Wave} {k m : ℝ} (h : Free k (Δ m) u du) (x : ℝ) :
    HasDerivAt (dataAt u du) (act (V k m x) (dataAt u du x)) x := by
  have d : HasDerivAt time (time x) x := (Real.hasDerivAt_exp x).neg
  have r := (h.d _ (negative x)).scomp x d
  have q := (h.dd _ (negative x)).scomp x d
  have z := ((dreal (time x)).scomp x d).mul q
  apply (HasDerivAt.prodMk r z).congr_deriv
  simp only [act,dataAt,V,eta_time,Function.comp_apply,potential,← Complex.coe_smul,smul_eq_mul,mul_one]
  have n := ofReal_ne_zero.mpr (negative x).ne
  congr 1
  field_simp
  ring

def continueMode (k m : ℝ) (u du : Wave) (w : ℂ) :=
  total (V k m) (dataAt u du 0) w

theorem continue_real {k m : ℝ} {u du : Wave} (h : Free k (Δ m) u du) (x : ℝ) :
    continueMode k m u du x = dataAt u du x :=
  match_real (entire_V k m) (dataAt u du) (data_deriv h) x

def pos (k m : ℝ) (w : ℂ) := (continueMode k m (Clock.BD.Schlafli.mode k m) (dmode k m) w).1
def neg (k m : ℝ) (w : ℂ) :=
  -I * (continueMode k m (fun x => I * conj (Clock.BD.Schlafli.mode k m x)) (fun x => I * conj (dmode k m x)) w).1

lemma pos_diff (k m : ℝ) : Differentiable ℂ (pos k m) :=
  (holomorphic (entire_V k m) _).fst
lemma neg_diff (k m : ℝ) : Differentiable ℂ (neg k m) :=
  (holomorphic (entire_V k m) _).fst.const_mul (-I)

theorem pos_real {k m : ℝ} (hk : 0 < k) (hm : m ≠ 0) (x : ℝ) :
    pos k m x = Clock.BD.Schlafli.mode k m (time x) := by
  rw [pos,continue_real (Clock.BD.Schlafli.free hk hm)]
  rfl

theorem neg_real {k m : ℝ} (hk : 0 < k) (hm : m ≠ 0) (x : ℝ) :
    neg k m x = conj (Clock.BD.Schlafli.mode k m (time x)) := by
  let H := vacuum hk hm
  change -I*(continueMode k m H.v H.dv x).1 = conj (H.u (time x))
  rw [continue_real H.negative]
  simp only [dataAt,Vacuum.v,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
end MWZ.LogPlane
