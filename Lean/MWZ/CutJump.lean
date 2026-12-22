module
public import MWZ.CutLate
import all MWZ.FiniteCollapsed
/-! Insert the physical Wightman weights into the switched identity.
At coincident times the values of the two propagators agree. Their
normal derivatives need not, and the two signed powers must be added. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk QFT.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable {m v t s : ℝ} (w : Cutoffs) (p : Model) {j : Vec} (hj : 0 < mag j)

def atSign (D : Pair) (b : Bool) := if b then D.greater else D.lesser

lemma weights (D : Pair) (a b : Bool) :
    propagator false a b D.greater D.lesser = (if a then D.lesser else D.greater) ∧
    propagator true a b D.greater D.lesser = atSign D b := by
  cases a <;> cases b <;> simp [propagator,atSign]

def deltaWeight (m s : ℝ) (u d : Bool) : ℂ :=
  let D := FiniteCollapsed.entry m (Modes.osc m s) (Modes.osc m s) u d
  D.lesser - D.greater

lemma weights_eq (m s : ℝ) :
    let a := (normSq (BD.late m) : ℂ) - normSq (BD.late (-m))
    deltaWeight m s true true = -a ∧ deltaWeight m s false false = a ∧
    deltaWeight m s false true = 0 ∧ deltaWeight m s true false = 0 := by
  let z := Modes.osc m s
  have f : conj z * z = 1 := by
    rw [show z = Modes.osc m s from rfl,Modes.osc,← exp_conj,← Complex.exp_add]
    simp [ix,mul_neg]
  obtain ⟨a,b,c,d⟩ := entries m z z
  have g := mul_comm z (conj z)
  simp only [deltaWeight,← show z = Modes.osc m s from rfl,a,b,c,d,FiniteCollapsed.scale,g,f,
    one_mul,sub_self,neg_sub, true_and]

theorem physical_jump (hm : 0 < m) (s : ℝ) :
    deltaWeight m s false false = 1/(2*(m:ℂ)) := by
  rw [(weights_eq m s).2.1,BD.late_low,BD.late_norm m hm,BD.thermal]
  have e : 0 < decay m := Real.exp_pos _
  have k : decay m < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos hm))
  have z : 1-decay m^2 ≠ 0 := by nlinarith
  have u := ofReal_ne_zero.mpr z
  push_cast at u ⊢
  field_simp

lemma powers (v : ℝ) (ht : t < 0) :
    Bulk.power (Δ v) t * Bulk.power (Δ (-v)) t = -(t:ℂ)^3 := by
  rw [Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),
    show Δ v + Δ (-v) = ((3:ℕ):ℂ) by unfold Δ ix;push_cast;ring,cpow_natCast,ofReal_neg]
  ring

def joinAt (q y b : Bool) (v t : ℝ) :=
  Bulk.power (Δ (-v)) t * pinch (Δ v) (localEdge w p hj q y b v t)

def traceAt (q y b : Bool) (t : ℝ) :=
  let U := Dyson.leg (mag j) b
  let G := hard w p hj q y b
  (t:ℂ)*(G.f t*U.v t - G.v t*U.f t) -
    if y then srcCoef p q y / 2 * Bulk.power (ix (freq p q)) t * (U.f t)^2 else 0

set_option maxHeartbeats 900000 in
lemma normal_form (q y b : Bool) (v : ℝ) (ht : t < 0) :
    joinAt w p hj q y b v t =
      (hard w p hj q y b).f t*(Dyson.leg (mag j) b).f t/2 +
        traceAt w p hj q y b t / (2 * Δ v) := by
  have hz : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have h := ofReal_ne_zero.mpr ht.ne
  have f := powers v ht
  cases y <;> simp only [joinAt,pinch,localEdge,traceAt,ite_true,ite_false,Bool.false_eq_true,
    boundary,flux,Pi.mul_apply]
  all_goals
    field_simp
    ring_nf
    simp only [mul_comm (Bulk.power (Δ (-v)) t) (Bulk.power (Δ v) t), f]
    ring

def seam (q y b : Bool) (s t : ℝ) :=
  ∑ u : Bool, deltaWeight p.m s u u * joinAt w p hj q y b (index p.m u) t

theorem seam_eq (q y b : Bool) (s : ℝ) (ht : t < 0) :
    seam w p hj q y b s t =
      I / (2*((p.m:ℂ)^2 + 9/4)) * traceAt w p hj q y b t := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have he := physical_jump hm s
  have f := weights_eq p.m s
  have k : deltaWeight p.m s true true = -(1/(2*(p.m:ℂ))) := by
    rw [← he,f.1,f.2.1]
  have z : Δ p.m ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have u : Δ (-p.m) ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have prod : Δ p.m * Δ (-p.m) = (p.m:ℂ)^2 + 9/4 := by
    unfold Δ ix
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [seam,Fintype.sum_bool,k,he,← prod]
  simp only [index,ite_true,Bool.false_eq_true,ite_false,normal_form w p hj q y b _ ht]
  field_simp [ofReal_ne_zero.mpr hm.ne']
  unfold Δ ix
  push_cast
  ring
end MWZ.Window.Split
