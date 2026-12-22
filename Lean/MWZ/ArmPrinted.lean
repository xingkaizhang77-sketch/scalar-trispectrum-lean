module
public import MWZ.ArmWaves
import all Clock.AppendixC
/-! At fixed positive lambda and mu the printed sum tone decays
strictly faster than exp(-pi*n*mu) / n^2 on either open ray. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

open Clock.Paper
variable {l m k r Λ α c : ℝ}
lemma fast {u : ℝ} (hu : 0<u) :
    Tendsto (fun n : ℝ => n*Clock.decay (n*u)) atTop (𝓝 0) := by
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _
      (mul_pos Real.pi_pos hu)).congr
  intro n
  rw [Real.rpow_one,Clock.decay,show -(Real.pi*u)*n= -(Real.pi*(n*u)) by ring]

lemma scaled_coeff (l m : ℝ) :
    conj (InIn.coeff l m) * (Clock.decay (l+m):ℂ) / ↑(Clock.decay m) =
      (↑(Clock.decay m+Clock.decay (2*l+m)):ℂ) -
        I*↑((1-Clock.decay m^2)*Clock.decay l : ℝ) := by
  have a : Real.exp (Real.pi*(l-m))*Clock.decay (l+m) = Clock.decay m*Clock.decay m := by
    simp only [Clock.decay,← Real.exp_add]
    congr 1
    ring
  have b : Clock.decay (l+m)*Clock.decay (l+m) = Clock.decay (2*l+m)*Clock.decay m := by
    simp only [Clock.decay,← Real.exp_add]
    congr 1
    ring
  have d : Clock.decay (l+m)=Clock.decay l*Clock.decay m := by
    simp only [Clock.decay,← Real.exp_add]
    congr 1
    ring
  have g : Clock.E l m * Clock.decay (l+m) = (Clock.decay m + Clock.decay (2*l+m))*Clock.decay m := by
    rw [Clock.E,add_mul,a,b,add_mul]
  rw [div_eq_iff (ofReal_ne_zero.mpr (show Clock.decay m ≠ 0 from (Real.exp_pos _).ne')),InIn.coeff,map_add,map_mul,
    conj_ofReal,conj_I,conj_ofReal,add_mul,← ofReal_mul,g,d]
  push_cast
  ring

lemma extinguish (hl : 0<l) (hm : 0<m) :
    Tendsto (fun n : ℝ => (n:ℂ)*(conj (InIn.coeff (n*l) (n*m)) *
      (Clock.decay (n*l+n*m):ℂ) / ↑(Clock.decay (n*m)))) atTop (𝓝 0) := by
  have x := ((fast hm).add (fast (show 0<2*l+m by positivity))).ofReal
  have y := (((BD.damp hm).const_sub 1).mul (fast hl)).ofReal.const_mul I
  have z := x.sub y
  norm_num at z
  apply z.congr
  intro n
  rw [scaled_coeff]
  push_cast
  rw [show n*(2*l+m)=2*(n*l)+n*m by ring]
  ring

theorem printed_high (α c : ℝ) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (ne : l ≠ m)
    (hk : 0<k) (hr : 0<r) :
    Tendsto (fun n : ℝ => (n:ℂ)^2 *
      AppendixA.plus (AppendixA.prefactor α Λ (n*m) k k r r) c (n*l) (n*m) /
      (Clock.decay (n*m):ℂ)) atTop (𝓝 0) := by
  have a := (AppendixA.prefactor_limit α Λ m k k r r hΛ hm hk hk hr hr).ofReal
  have v := continuous_normSq.continuousAt.tendsto.comp
    (AppendixC.vertex_rate hm.ne' ne.symm (1-c))
  have g := scaled_limit.comp (tendsto_id.atTop_mul_const (add_pos hl hm))
  have t := (((a.const_mul 2).mul (extinguish hl hm)).mul v.ofReal).mul g.ofReal
  simp only [mul_zero,zero_mul] at t
  apply t.congr
  intro n
  simp only [Function.comp_apply, id_eq,mul_add n l m,AppendixA.plus,normSq_mul,
    AppendixA.vertex_eq,unscale,ofReal_mul,ofReal_ofNat]
  ring

end MWZ.Arm
