module
public import MWZ.PulseEdge
/-! The two light frequencies on a common hard surface. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000

def direct (k s d : ℝ) := normPair k * (k:ℂ)^2 * (1+s*(d:ℂ))
def nextCoeff (l k s d : ℝ) := normPair k * I * k * ((s:ℂ)-(ix l-1)*d)
def body (l k m s d : ℝ) (t : ℝ) :=
  direct k s d * tone (Δ (m+l)) (k*(s+d)) t +
  nextCoeff l k s d * tone (Δ (m+l)-1) (k*(s+d)) t

lemma merge (k m s l d : ℝ) {t : ℝ} (ht : 0<t) :
    tone (Δ m) (k*s) t * tone (ix l) (k*d) t = tone (Δ (m+l)) (k*(s+d)) t := by
  rw [tone,tone,tone,mul_mul_mul_comm,← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),← exp_add]
  simp only [Δ,ix,ofReal_add,ofReal_mul]
  ring_nf

lemma single (l : ℝ) {d : ℝ} (hd : (d:ℂ)^2=1) {t : ℝ} (ht : 0<t) :
    pulse m k s u t * earlyBracket l (Bulk.external k d hd) v dv (-t) =
    extNorm k * (body l k m s d t +
      tone (Δ (m+l)) (k*(s+d)) t * coeff l k s d u v dv t) := by
  have n := ofReal_ne_zero.mpr ht.ne'
  have p : pulse m k s u t = tone (Δ m) (k*s) t * H u t := by
    simp only [pulse,tone,ofReal_mul,mul_assoc]
  have a : tone (Δ (m+l)-1) (k*(s+d)) t =
      tone (Δ (m+l)) (k*(s+d)) t * (t:ℂ)⁻¹ := by
    simp only [tone,sub_eq_add_neg,cpow_add _ _ n,cpow_neg,cpow_one]
    ring
  rw [bracket l hd ht,p,body,a,← merge k m s l d ht]
  have y : left l k d t * normPair k + right k d t * (I*k*s*normPair k) =
      direct k s d + nextCoeff l k s d * (t:ℂ)⁻¹ + (ix l-1)*normPair k*((t:ℂ)^2)⁻¹ := by
    unfold left right direct nextCoeff
    linear_combination -(k:ℂ)^2*d*s*normPair k * I_sq
  unfold coeff
  linear_combination extNorm k * tone (Δ m) (k*s) t * tone (ix l) (k*d) t * y

def pole (l k m t : ℝ) := extNorm k * (-I*l/2) * tone (Δ (m+l)-1) 0 t
def tailWave (l k m s t : ℝ) := -(s:ℂ) * extNorm k * body l k m s s t

lemma slow (l m : ℝ) (hk : 0 < k) (hs : s^2=1) (t : ℝ) :
    (s:ℂ)*extNorm k * body l k m s (-s) t = pole l k m t := by
  have sc : (s:ℂ)^2=1 := by exact_mod_cast hs
  have n := ofReal_ne_zero.mpr hk.ne'
  have a : direct k s (-s)=0 := by
    simp [direct,← sq,sc]
  have c : (s:ℂ)*nextCoeff l k s (-s)= -I*l/2 := by
    rw [nextCoeff,normPair,ix,ofReal_neg]
    field_simp
    ring_nf
    simp only [sc,I_sq]
    ring
  simp only [body,pole,a,zero_mul,zero_add,add_neg_cancel,mul_zero]
  rw [← c];ring

theorem expansion (l : ℝ) (hk : 0 < k) (hs : s^2=1) {t : ℝ} (ht : 0<t) :
    pulse m k s u t * pairEdge l k v dv (-t) - pole l k m t - tailWave l k m s t =
      extNorm k * (tone (Δ (m+l)) (k*(s+ -1)) t * coeff l k s (-1) u v dv t -
        tone (Δ (m+l)) (k*(s+1)) t * coeff l k s 1 u v dv t) := by
  have h := slow l m hk hs t
  have a := single (m:=m) (k:=k) (s:=s) (d:=-1) (u:=u) (v:=v) (dv:=dv) l (by norm_num) ht
  have b := single (m:=m) (k:=k) (s:=s) (d:=1) (u:=u) (v:=v) (dv:=dv) l (by norm_num) ht
  simp only [ofReal_neg,ofReal_one] at a b
  rw [pairEdge,mul_sub,a,b,← h,tailWave]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    simp only [neg_neg,ofReal_neg,ofReal_one] <;> ring

end MWZ.Pulse
