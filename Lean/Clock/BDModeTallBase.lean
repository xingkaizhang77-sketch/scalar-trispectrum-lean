module
public import Clock.InitialFamily
public import Clock.InitialEdge
/-! Frequency resolution of the quadratic adjoint's initial endpoint.
The counter-rotating coefficient is treated separately in each leg. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial.Tall
open InIn

abbrev bounded (f : Wave) := FastFamily 0 0 (fun _ => f)
abbrev small (f : Wave) := SlowFamily 0 0 (fun _ => f)
def affine (A B : ℂ) (t : ℝ) := A+B/t

variable {r m s d : ℝ} {u du v dv : Wave}

lemma fixed (c : ℂ) : bounded (fun _ => c) :=
  FastFamily.const _ continuous_const

lemma affine_bound (A B : ℂ) : bounded (affine A B) := by
  unfold bounded affine
  simpa only [div_eq_mul_inv] using (fixed A).add ((fixed B).mul FastFamily.inv)

lemma demod_b (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hd : d^2=1) : bounded (demod r d u du) :=
  FastFamily.of_bound (demod_bound bd) (demod_rate hu bd hr hd) (demod_regular hu hr hd)

lemma demod_s (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) : small (demod r s u du) :=
  SlowFamily.of_bound (reverse_decay hu bd hr hs) (demod_regular hu hr hs).continuousOn

def phase (a r t : ℝ) := exp (I*r*a*t)
def coeff (a r t : ℝ) := -(a:ℂ)*I*extNorm r*(1/t-I*r*a)

lemma coeff_b (a r : ℝ) : bounded (coeff a r) := by
  convert affine_bound (-(a:ℂ)*I*extNorm r*(-I*r*a)) (-(a:ℂ)*I*extNorm r) using 1
  ext t : 1
  unfold coeff affine
  ring

lemma source_eq (l r t : ℝ) (v : Wave) (ht : 0 < t) :
    (t:ℂ)^2*integrand l r v (-t) =
      phase (-1) r t*(t:ℂ)^ix l*coeff (-1) r t*H v t +
      phase 1 r t*(t:ℂ)^ix l*coeff 1 r t*H v t := by
  have n := ofReal_ne_zero.mpr ht.ne'
  simp only [phase,coeff,integrand,density,source,phaseSource,external,light,plane,H,power,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,ofReal_neg,ofReal_one,neg_neg]
  rw [show -I*r*(-1)*-(t:ℂ) = I*r*(-1)*t by ring,show -I*r*1*-(t:ℂ)=I*r*1*t by ring]
  field_simp
  ring

lemma resolve_H (a r t : ℝ) (u du : Wave) :
    phase a r t * H u t =
      exp (I*↑((a-1)*r)*t)*demod r 1 u du t +
      exp (I*↑((a-(-1))*r)*t)*demod r (-1) u du t := by
  have e (j : ℝ) : exp (I*↑((a-j)*r)*t)*demod r j u du t =
      phase a r t * D r j u du t := by
    rw [demod,← mul_assoc,← exp_add,phase]
    congr 2
    push_cast
    ring
  rw [e,e,← mul_add]
  simp only [D,ofReal_neg]
  ring

def part (l r d : ℝ) (A B : ℂ) (u du v : Wave) (t : ℝ) :=
  affine A B t * demod r d u du t * C l r v (-t) 0

lemma part_b (l : ℝ) (A B : ℂ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hd : d^2=1) :
    bounded (part l r d A B u du v) :=
  ((affine_bound A B).mul (demod_b hu bd hr hd)).mul
    (FastFamily.of_bound ((past_limit l hv bg hm).isBigO_one ℝ)
      (time_rate l hv bg hm le_rfl) (C_regular l hv bg hm))

def test (p q r s d : ℝ) := extNorm p * extNorm q * (I*((p:ℂ)+q)*s + d*I*r)
def slope (p q m : ℝ) := extNorm p * extNorm q * (Δ m+1)

lemma edge_resolve (p q m s r : ℝ) (u du : Wave) (hr : 0 < r) (hs : s^2=1)
    {t : ℝ} (ht : 0 < t) :
    edge p q m s 2 u du (-t) =
      (t:ℂ)^(Δ m+1)*exp (I*↑(freqAt r s 1 (p+q))*t)*
        (affine (test p q r s 1) (slope p q m) t * demod r 1 u du t) +
      (t:ℂ)^(Δ m+1)*exp (I*↑(freqAt r s (-1) (p+q))*t)*
        (affine (test p q r s (-1)) (slope p q m) t * demod r (-1) u du t) := by
  have n := ofReal_ne_zero.mpr ht.ne'
  have rn := ofReal_ne_zero.mpr hr.ne'
  have se : (s:ℂ)^2=1 := by exact_mod_cast hs
  have e (d : ℝ) : exp (I*↑(freqAt r s d (p+q))*t)*demod r d u du t =
      exp (-I*p*s*↑(-t:ℝ))*exp (-I*q*s*↑(-t:ℝ))*D r d u du t := by
    rw [demod,← mul_assoc,← exp_add,← exp_add]
    congr 2
    unfold freqAt
    push_cast
    ring
  rw [cpow_add _ _ n,cpow_one, mul_mul_mul_comm _ _ _ (demod r 1 u du t),e,
    mul_mul_mul_comm _ _ _ (demod r (-1) u du t),e]
  simp only [edge,power,plane,affine,test,slope,D,H,J,neg_neg,ofReal_neg,ofReal_one,
    Nat.cast_ofNat]
  generalize exp (-I*p*s* -(t:ℂ)) = P
  generalize exp (-I*q*s* -(t:ℂ)) = Q
  field_simp [I_ne_zero]
  ring_nf
  simp only [se,show (s:ℂ)^3=s by rw [pow_succ,se,one_mul]]
  ring

end Clock.Bulk.SK.Initial.Tall
