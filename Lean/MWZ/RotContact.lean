module
public import MWZ.RotClosed
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late
open MWZ.Window



/-- The y = 0 slice discarded by mixedPart. The time-dependent background
phases satisfy z*w = 1. The fourth coefficient is displayed separately. -/
def expTaylor3 (p x : ℂ) := 1 + x*p + (x*p)^2/2 + (x*p)^3/6
def pure3 (c α Λ l B C X U Q x : ℂ) :=
  (1-c)/Λ^2 * (-(l*Λ)^2-2*l*Λ*x*U+x^2*Q)*B*C +
    α*(B*expTaylor3 (-I*X/Λ) x + C*expTaylor3 (I*X/Λ) x)

lemma rem5 (p : ℂ) :
    (fun x => exp (x*p) - (expTaylor3 p x + (x*p)^4/24)) =O[𝓝 0] fun x : ℂ => x^5 := by
  have hp : Tendsto (fun x : ℂ => x*p) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℂ => x*p) by fun_prop).tendsto 0
  have h := (Complex.exp_sub_sum_range_isBigO_pow 5).comp_tendsto hp
  have h' := (isBigO_refl (fun x : ℂ => x^5) (𝓝 0)).const_mul_left (p^5)
  apply (h.trans (h'.congr (fun x => by simp [mul_pow, mul_comm]) (fun _ => rfl))).congr_left
  intro x
  norm_num [expTaylor3,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1500000 in
theorem pure_contact (c α Λ l z w B C X U Q : ℂ) (hw : z*w=1) :
    (fun x => Action.perturbed c α Λ l z w B C X U Q 0 0 x 0 -
       (pure3 c α Λ l B C X U Q x + α*(B+C)*X^4*x^4/(24*Λ^4))) =O[𝓝 0] fun x : ℂ => x^5 := by
  apply (((rem5 (-I*X/Λ)).const_mul_left (α*B)).add
    ((rem5 (I*X/Λ)).const_mul_left (α*C))).congr_left
  intro x
  have hi : I^4 = 1 := by rw [show 4=2*2 by rfl,pow_mul,I_sq]; norm_num
  simp only [Action.perturbed,Action.interaction,pure3,zero_mul,add_zero,
    show (-I)^4 = 1 by rw [Even.neg_pow (⟨2,rfl⟩ : Even 4),hi],mul_pow,div_pow,hi]
  linear_combination -((1-c)/Λ^2 * (-(l*Λ)^2-2*l*Λ*x*U+x^2*Q)*B*C +
    α*(B*exp (x*(-I*X/Λ)) + C*exp (x*(I*X/Λ)))) * hw

/-- Check the pole without the contact vertex. First isolate the precise
cubic coefficient of the external branch difference. -/
abbrev Fourth (f : Wave) := f =O[future] fun t => t^4
lemma taylor4 (p : ℂ) :
    Fourth (fun t => exp (t*p) - expTaylor3 p t) := by
  have hp : Tendsto (fun x : ℝ => (x:ℂ)*p) future (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))).mul_const p
  have h := (Complex.exp_sub_sum_range_isBigO_pow 4).comp_tendsto hp
  have g : (fun t : ℝ => ((t:ℂ)*p)^4) =O[future] fun t => t^4 := by
    apply IsBigO.of_bound (‖p‖^4)
    filter_upwards with t
    simp [mul_pow,mul_comm]
  apply (h.trans g).congr_left
  intro x
  norm_num [expTaylor3,Finset.sum_range_succ,Nat.factorial]

lemma ext4 (p : ℂ) :
    Fourth (fun t => (1-t*p)*exp (t*p) - (1-(t*p)^2/2-(t*p)^3/3)) := by
  have u : bounded (fun t => 1-t*p) := by
    have h : Continuous (fun t : ℝ => 1-(t:ℂ)*p) := by fun_prop
    exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have e := u.mul (taylor4 p)
  simp only [one_mul] at e
  have g : Fourth (fun t => (t:ℂ)^4) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    simp
  apply (e.sub (g.const_mul_left (p^4/6))).congr_left
  intro t
  unfold expTaylor3
  ring

def cubicCoeff (p : Vec) := 2*I*(mag p:ℂ)^3/3
lemma gap_lead (p : Vec) :
    Fourth (fun t => gap (mag p) t - cubicCoeff p*(t:ℂ)^3) := by
  apply ((ext4 (I*mag p)).sub (ext4 (-I*mag p))).congr_left
  intro t
  have hi : I^3 = -I := by rw [pow_succ,I_sq]; ring
  simp [gap,leg,sg,light,plane,cubicCoeff]
  ring_nf
  simp [hi]
  ring


lemma fourth_div {f : Wave} {d : ℂ} (h : Fourth (fun t => f t - d*(t:ℂ)^3)) :
    Edge (fun t => f t/(t:ℂ)^3) d := by
  obtain ⟨C,_,H⟩ := h.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [H.bound,self_mem_nhdsWithin] with t ht hn
  have ne := (mem_Iio.mp hn).ne
  rw [div_sub' (pow_ne_zero _ (ofReal_ne_zero.mpr ne)),norm_div,norm_pow,norm_real]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr ne) 3)).mpr
  rw [mul_comm ((t:ℂ)^3)]
  apply ht.trans
  rw [norm_pow]
  exact le_of_eq (by ring)

def lightProd (p q r s : Vec) (σ : Bool) (t : ℝ) : ℂ :=
  (ext p σ).f t*(ext q σ).f t*(ext r σ).f t*(ext s σ).f t

def coeff4 (p q r s : Vec) := cubicCoeff p + cubicCoeff q + cubicCoeff r + cubicCoeff s

lemma product_lead (p q r s : Vec) :
    Edge (fun t => (lightProd p q r s true t-lightProd p q r s false t)/(t:ℂ)^3)
      (coeff4 p q r s) := by
  have H (i : Vec) : Edge (fun t => gap (mag i) t/(t:ℂ)^3) (cubicCoeff i) :=
    fourth_div (gap_lead i)
  have x := (((H p).mul (ext q false).edge).mul (ext r false).edge).mul (ext s false).edge
  have y := (((H q).mul (ext p true).edge).mul (ext r false).edge).mul (ext s false).edge
  have z := (((H r).mul (ext p true).edge).mul (ext q true).edge).mul (ext s false).edge
  have w := (((H s).mul (ext p true).edge).mul (ext q true).edge).mul (ext r true).edge
  have h := ((x.add y).add z).add w
  simp only [mul_one] at h
  apply h.congr_left
  intro t
  simp only [ext,lightProd,gap,coeff4]
  ring

def contactCoeff (S : Setup) := chi S S.l + chi S (-S.l)
def contactOnly (S : Setup) (p q r s : Vec) : Wave :=
  fun t => contactCoeff S * (lightProd p q r s true t - lightProd p q r s false t)

lemma empty_subset (S : Setup) (p q r s : Vec) (σ : Bool) (t : ℝ) :
    (-(-I))^4 * atB (bare S S.l) σ t * lightProd p q r s σ t +
      (-I)^4 * atB (bare S (-S.l)) σ t * lightProd p q r s σ t =
      contactCoeff S * lightProd p q r s σ t := by
  have h : I^4=1 := by rw [show 4=2*2 by rfl,pow_mul,I_sq]; norm_num
  simp only [contactCoeff,atB,bare,neg_neg,Even.neg_pow (show Even 4 from ⟨2,rfl⟩),h]
  ring

/-- Diagnostic: deleting the pure contact graph leaves this coefficient
of 1/t. The coefficient may vanish for special masses. -/
theorem without_contact (S : Setup) (p q r s : Vec) :
    Edge (fun t => (t:ℂ)*((closedNumerator S p q r s t - contactOnly S p q r s t)/(t:ℂ)^4))
      (-contactCoeff S * coeff4 p q r s) := by
  have h : Edge (fun t => closedNumerator S p q r s t/(t:ℂ)^3) 0 :=
    fourth_div (by simpa [Fourth] using (sum_before_limit S p q r s).1)
  have e := h.add ((econst (-contactCoeff S)).mul (product_lead p q r s))
  rw [zero_add] at e
  apply e.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp ht).ne
  unfold contactOnly
  field_simp
  ring
end MWZ.Late
