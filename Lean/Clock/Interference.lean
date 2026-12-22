module
public import Clock.Amplitudes
/-! Ratio of the hard factors in C.6 and C.2 for the scan in Appendix C.
The same soft mixing, SK sum and normalization multiply both factors. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

def directHard (α m : ℝ) :=
  1+C (1/2) (ix 40) (Δ (-m)) (conj (χ α 40 m)/α)
def fullHard (m : ℝ) := V (1/2) (ix 40) (Δ (-m))
def num (m : ℝ) := ((9/4-m*(m+40)+1600)^2+9/4*(2*m+40)^2)/4
def den (m : ℝ) := (m^2+9/4)*(9/16+(m/2+60)^2)
lemma posDen (m : ℝ) : 0 < den m := by unfold den; positivity
lemma hard_ratio (α m : ℝ) (ha : α ≠ 0) :
    normSq (fullHard m / directHard α m) = num m / den m ∧ directHard α m ≠ 0 := by
  let z := Δ (-m)
  let t := ix 40
  obtain ⟨hz,ht,hh,_⟩ := dictionary α 40 m (-m) ha (by ring)
  have f : fullHard m = ((z*(z-t)-t^2)/2)/(z*(z-t)) := by
    unfold fullHard V z t
    field_simp
    ring
  have g : directHard α m = (z/2-3*t/2)/(z-t) := by
    rw [directHard,(raw_factors (1/2) hz ht hh).1]
    unfold z t
    field_simp
    ring
  have hn : normSq (z/2-3*t/2) = 9/16+(m/2+60)^2 := by
    norm_num [normSq_apply,z,t,Δ,ix]
    ring
  have he : normSq ((z*(z-t)-t^2)/2) = num m := by
    norm_num [normSq_apply,z,t,Δ,ix,num,pow_two]
    ring
  have hv : z/2-3*t/2 ≠ 0 := by
    apply mt normSq_eq_zero.mpr
    rw [hn]
    positivity
  rw [g,f]
  refine ⟨?_,div_ne_zero hv ht⟩
  rw [normSq_div,normSq_div,he,normSq_div,hn,normSq_mul]
  have ht' : normSq (z-t) ≠ 0 := mt normSq_eq_zero.mp ht
  rw [show normSq z = m^2+9/4 by simp [z,sqΔ,D],den]
  field_simp

lemma scan (α m : ℝ) (ha : α ≠ 0) (hm : 10 ≤ m) :
    ‖fullHard m‖ < ‖directHard α m‖ ∧
    (m^2+9/4 = (24.8:ℝ)^2 → 0.037 < ‖fullHard m/directHard α m‖ ∧
      ‖fullHard m/directHard α m‖ < 0.038) := by
  obtain ⟨e,ne⟩ := hard_ratio α m ha
  rw [normSq_eq_norm_sq] at e
  have dp := posDen m
  constructor
  · have h : num m/den m < 1 := by
      rw [div_lt_iff₀ dp,one_mul]
      unfold num den
      nlinarith [show 100 ≤ m^2 by nlinarith,show 1000 ≤ m^3 by
        nlinarith [mul_le_mul_of_nonneg_left (show 100 ≤ m^2 by nlinarith) (show 0 ≤ m by linarith)]]
    rw [← e] at h
    have l : ‖fullHard m/directHard α m‖ < 1 := by nlinarith
    rwa [norm_div,div_lt_one (norm_pos_iff.mpr ne)] at l
  · intro mass
    have a : 24.75 ≤ m := by nlinarith
    have b : m ≤ 24.76 := by nlinarith
    have lo : 0.037^2 < num m/den m := by
      rw [lt_div_iff₀ dp]
      unfold num den
      ring_nf
      nlinarith [congrArg (fun x : ℝ => x*m) mass,congrArg (fun x : ℝ => x^2) mass]
    have hi : num m/den m < 0.038^2 := by
      rw [div_lt_iff₀ dp]
      unfold num den
      ring_nf
      nlinarith [congrArg (fun x : ℝ => x*m) mass,congrArg (fun x : ℝ => x^2) mass]
    rw [← e] at lo hi
    constructor <;> nlinarith [norm_nonneg (fullHard m/directHard α m)]

def diagramA (α m : ℝ) :=
  (1/2:ℂ)*g 40 m (-m)*directHard α m*(sk (40-m)*J (40-m))

lemma comparison (α m : ℝ) (ha : α ≠ 0) (hm : 10 ≤ m) :
    ‖three (1/2) 40 m‖ < ‖diagramA α m‖ ∧
    (m^2+9/4 = (24.8:ℝ)^2 → 0.037 < ‖three (1/2) 40 m‖ / ‖diagramA α m‖ ∧
      ‖three (1/2) 40 m‖ / ‖diagramA α m‖ < 0.038) := by
  have hm' : 0 < m := by linarith
  have hg : g 40 m (-m) ≠ 0 := by
    apply mt normSq_eq_zero.mpr
    rw [mod_g _ _ _ (by norm_num) hm' (.inr rfl)]
    have := sh_pos hm'
    have := sh_pos (by norm_num : (0:ℝ) < 40)
    have := ch_pos (40+ -m)
    have := D_pos (40+m)
    have := D_pos (40-m)
    positivity
  have hj : sk (40-m)*J (40-m) ≠ 0 := by
    apply mt normSq_eq_zero.mpr
    rw [mod_sk,ratio]
    positivity
  have e : three (1/2) 40 m = (1/2:ℂ)*g 40 m (-m)*fullHard m*(sk (40-m)*J (40-m)) := by
    simp only [three,fullHard,ofReal_div,ofReal_one,ofReal_ofNat]
    ring
  obtain ⟨lt,q⟩ := scan α m ha hm
  rw [e,diagramA,norm_mul,norm_mul _ (sk (40-m)*J (40-m)),norm_mul,norm_mul _ (directHard α m)]
  have hn := norm_pos_iff.mpr (mul_ne_zero (by norm_num : (1/2:ℂ) ≠ 0) hg)
  have hp := norm_pos_iff.mpr hj
  constructor
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt hn) hp
  · rw [mul_div_mul_right _ _ hp.ne',mul_div_mul_left _ _ hn.ne',← norm_div]
    exact q
end Clock.BD
