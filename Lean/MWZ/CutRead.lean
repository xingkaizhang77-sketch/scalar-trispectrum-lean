module
public import MWZ.CutSew
import all MWZ.FiniteCollapsed
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Original.Bridge MWZ.Modes
variable (P : MWZ.Window.Model) {k u ks : ℝ} (e r : ℝ)
lemma reverse_end (v : ℝ) :
    endpoint P false (-v) =
    let E := endpoint P true v
    ⟨-E.w,conj E.u,conj E.v⟩ := by
  simp only [Window.Split.endpoint,coefficient,Window.Split.freq,gradCoef,plainCoef,multiplier,pinch,srcCoef,Window.charge,
    Bool.false_eq_true,ite_false,ite_true,End.mk.injEq,Δ,ix,move,map_neg,map_mul,map_add,map_sub,
    map_div₀,map_pow,map_one,map_ofNat,conj_ofReal,ofReal_neg,conj_I,starRingEnd_self_apply]
  ring_nf
  trivial

def physicalData (ks k : ℝ) : Data :=
  weighted ks P.m fun a v =>
    let E := endpoint P true v
    I * MWZ.sign a * extNorm k ^ 2 * (2*(k:ℂ))^(-s E.w) * raw E (I*MWZ.sign a) e r

lemma scale_phase (hk : 0 < k) (l v : ℝ) :
    extNorm k ^ 2 * (2*(k:ℂ))^(-s (l+v)) =
    (hardScale k k : ℂ) * osc l (1/(k+k)) * osc v (1/(k+k)) := by
  have h := add_pos hk hk
  have w : (k+k)^3/(k+k)^((3:ℝ)/2) = (k+k)^((3:ℝ)/2) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos h _).ne',← Real.rpow_add h]
    norm_num
  have j : ↑(extNorm k).re = extNorm k := by
    have a : extNorm k = (↑(1/(2*k^3):ℝ):ℂ) := by simp [extNorm]
    rw [a,ofReal_re]
  have z := ofReal_ne_zero.mpr h.ne'
  rw [hardScale,w,ofReal_mul,ofReal_mul,j,ofReal_cpow h.le,
      show 2*(k:ℂ) = ↑(k+k) by push_cast; ring]
  rw [cpow_def_of_ne_zero z,cpow_def_of_ne_zero z,osc,osc,one_div,Real.log_inv,
    ← ofReal_log h.le]
  simp only [s,ix,ofReal_neg,ofReal_add,ofReal_div,ofReal_ofNat,ofReal_mul,mul_assoc,
    ← Complex.exp_add]
  rw [sq,mul_assoc]
  congr 2
  ring_nf

lemma shifted_amp (hk : 0 < k) (hs : 0 < ks) (a b : Bool) :
    amp ks P.m b a * osc (index P.m a) (1/(k+k)) = amp (ks/(k+k)) P.m b a := by
  have g := osc_mul P.m hs (div_pos one_pos (add_pos hk hk))
  rw [mul_one_div] at g
  have n (t : ℝ) : osc (-P.m) t = conj (osc P.m t) := by simp [osc,ix,← exp_conj]
  cases a <;> cases b <;> simp only [amp,term,index,ite_true,Bool.false_eq_true,ite_false,
    Bool.not_true,Bool.not_false,g,n,map_mul,starRingEnd_self_apply] <;> ring

lemma physical_side (hk : 0 < k) (hs : 0 < ks) :
    physicalData P e r ks k = side (endpoint P true (-P.m)) (endpoint P true P.m)
       P.m P.l (k+k) ks e r (hardScale k k) := by
  funext b a
  have g (u : Bool) :
      amp ks P.m b u * (I*MWZ.sign a * extNorm k ^ 2 *
        (2*(k:ℂ))^(-s (endpoint P true (index P.m u)).w) *
        raw (endpoint P true (index P.m u)) (I*MWZ.sign a) e r) =
      (hardScale k k : ℂ) * osc P.l (1/(k+k)) * (I*MWZ.sign a) *
        (amp (ks/(k+k)) P.m b u * raw (endpoint P true (index P.m u)) (I*MWZ.sign a) e r) := by
    rw [mul_assoc (I*_) (_^2),show (endpoint P true (index P.m u)).w = P.l+index P.m u from rfl,
      scale_phase hk, ← shifted_amp P hk hs u b]
    ring
  simp only [physicalData,weighted,Fintype.sum_bool,g]
  simp only [side,unitSide,index,ite_true,
    Bool.false_eq_true,ite_false]
  ring
end MWZ.Ray
