module
public import MWZ.RotArms
public import MWZ.WindowVertex
public import Clock.BDModeVacuum
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late


def Cubic (f : Wave) := f =O[future] fun t => t^3
def sg (s : Bool) : ℂ := if s then -1 else 1
lemma sg2 (s : Bool) : (sg s)^2=1 := by cases s <;> simp [sg]
def leg (p : ℝ) (s : Bool) : Q 1 :=
  let u := light p (sg s) 1 (sg2 s)
  let h := (light_jet p (sg s) 1 (sg2 s)).value
  ⟨⟨u.f,u.cf,by
    have r := (qEdge h).bd.add (bconst 1)
    simpa only [sub_add_cancel] using r⟩,h⟩
def speed (p : ℝ) (s : Bool) : Q 0 :=
  let u := light p (sg s) 1 (sg2 s)
  have h : quad (vel u.v) := by
    apply (light_jet p (sg s) 1 (sg2 s)).slope.neg_left.congr_left
    intro x
    simp only [vel,Bulk.logDeriv,u,neg_mul]
  ⟨⟨vel u.v, cvel u.cv,(qEdge h).bd⟩,by simpa using h⟩
def gap (p : ℝ) : Wave := fun t => (leg p true).f t - (leg p false).f t
def vgap (p : ℝ) : Wave := fun t => (speed p true).f t - (speed p false).f t

lemma exp3 {x:ℂ}(h:‖x‖≤1): ‖(1-x)*exp x - (1-x^2/2)‖ ≤ 2*‖x‖^3 := by
  have a := Complex.exp_bound' (x := x) (n := 3) (by norm_num; linarith)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have b := Complex.norm_exp_sub_one_sub_id_le h
  rw [show (1-x)*exp x - (1-x^2/2) = (exp x - (1+x+x^2/2)) - x*(exp x-1-x) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left b (norm_nonneg x),pow_nonneg (norm_nonneg x) 3]

lemma gap_cube (p : ℝ) : Cubic (gap p) := by
  have hz : Tendsto (fun t : ℝ => I*p*(t:ℂ)) future (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))).const_mul (I*p))
  apply IsBigO.of_bound (4*‖p‖^3)
  filter_upwards [hz.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with t ht
  let z : ℂ := I*p*t
  have s : ‖z‖ ≤ 1 := ht.le
  have a := exp3 s
  have b := exp3 (show ‖-z‖ ≤ 1 by simpa using s)
  rw [neg_sq] at b
  have h : gap p t =
      ((1-z)*exp z - (1-z^2/2)) - ((1- -z)*exp (-z) - (1-z^2/2)) := by
    simp [gap,leg,sg,light,plane,z]
    ring
  rw [h]
  apply (norm_sub_le _ _).trans
  apply (add_le_add a b).trans
  simp only [z,norm_neg,norm_mul,norm_pow,Complex.norm_real,norm_I,one_mul]
  exact le_of_eq (by ring)

lemma vgap_cube (p : ℝ) : Cubic (vgap p) := by
  have hz : Tendsto (fun t : ℝ => I*p*(t:ℂ)) future (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))).const_mul (I*p))
  apply IsBigO.of_bound (4*‖p‖^3)
  filter_upwards [hz.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with t ht
  let z : ℂ := I*p*t
  have s : ‖z‖ ≤ 1 := ht.le
  have h : vgap p t = -(p:ℂ)^2*(t:ℂ)^2*((exp z - 1) - (exp (-z) - 1)) := by
    simp [vgap,speed,sg,light,vel,plane,z]
    ring
  rw [h,norm_mul]
  have b := (norm_sub_le (exp z - 1) (exp (-z) - 1)).trans
    (add_le_add (Complex.norm_exp_sub_one_le s)
      (Complex.norm_exp_sub_one_le (show ‖-z‖ ≤ 1 by simpa using s)))
  apply (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans
  simp only [z,norm_neg,norm_mul,norm_pow,Complex.norm_real,norm_I,one_mul]
  exact le_of_eq (by ring)

def Q.scale {z : ℂ} (d : ℂ) (u : Q z) : Q (d*z) :=
  ⟨(fixed d).times u.toW, by
    apply (u.jet.const_mul_left d).congr_left
    intro t
    simp [W.times,fixed,mul_sub]⟩
def Q.fac (d : ℂ) (u : Q 0) : Q 0 :=
  ⟨(fixed d).times u.toW,by simpa [W.times,fixed] using (u.jet.const_mul_left d)⟩
def Q.sum0 (u v : Q 0) : Q 0 :=
  ⟨⟨fun t => u.f t+v.f t,u.reg.add v.reg,u.bd.add v.bd⟩,
   by simpa using u.jet.add v.jet⟩
def tSquare : Q 0 := by
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  exact ⟨⟨_,(continuous_ofReal.pow 2).continuousOn,(qEdge h).bd⟩,by simpa using h⟩

open MWZ.Window in
def gradient (p q : Vec) (s : Bool) : Q 0 :=
  ((speed (mag p) s).insert (speed (mag q) s).toW).fac (-1) |>.sum0
    (((tSquare.insert (leg (mag p) s).toW).insert (leg (mag q) s).toW).fac (-scalar p q))
end MWZ.Late
