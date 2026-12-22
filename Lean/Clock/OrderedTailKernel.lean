module
public import Clock.OrderedTail
/-! The normalized A.12 kernel on the open unit triangle.
The Taylor subtraction is made in h=1/R at fixed physical times,
so each subtracted term is a nonnegative integral power of h. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

def coeff (p : End) (z : ℂ) : ℕ → ℂ
  | 0 => p.u
  | 1 => p.u*z
  | 2 => (p.u*z^2+p.v)/4
  | 3 => p.v*z/4
  | 4 => p.v*z^2/8
  | _ => 0

theorem expand (p : End) (b : ℂ) (e x : ℝ) :
    p.k b e x = M (s p.w) (tilt b e) x * ∑ i ∈ Finset.range 5, coeff p (tilt b e) i * (x:ℂ)^i := by
  norm_num [End.k,vertex,leg,diff,Finset.sum_range_succ,coeff]
  ring

private lemma norm_phase (w : ℝ) {h : ℝ} (hh : 0 < h) :
    (↑(h^((3:ℝ)/2)):ℂ) * cis (w*Real.log (1/h)) = (h:ℂ)^(-s w) := by
  have hc (a : ℝ) : cis a = Complex.exp (ix a) := by
    apply Complex.ext <;> simp [ix,cis]
  rw [hc, ofReal_cpow hh.le,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hh.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hh.ne'), ← exp_add,one_div, Real.log_inv]
  unfold s ix
  push_cast
  rw [ofReal_log hh.le]
  congr 1
  ring

def weight (w v y : ℝ) := (v:ℂ)^(s w-1)/(y:ℂ)^4

lemma rescale (w : ℝ) (z : ℂ) {h v y : ℝ} (hh : 0 < h) (hv : 0 < v) (hy : 0 < y) :
    (↑(h^((3:ℝ)/2)):ℂ) * cis (w*Real.log (1/h)) * ↑(h*y) *
      (M (s w) z (h*v*y) * conj (M (s w) (conj z) y)) =
      weight w v y * exp (-z*(h*v*y:ℝ)) * exp (-z*y) := by
  have hn := ofReal_ne_zero.mpr hh.ne'
  have yn := ofReal_ne_zero.mpr hy.ne'
  have eq : conj ((y:ℂ)^(s w-1)) = (y:ℂ)^(conj (s w-1)) := by
    rw [cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hy.le,Real.pi_ne_zero.symm]),conj_ofReal]
  have h₁ : (h:ℂ)^(-s w) * ↑h * (h:ℂ)^(s w-1) = 1 := by
    rw [cpow_sub _ _ hn,cpow_one,cpow_neg]
    field_simp [cpow_ne_zero_iff.mpr (Or.inl hn)]
  have h₂ : (y:ℂ)^(s w-1)*(y:ℂ)^(conj (s w-1)) = 1/(y:ℂ)^5 := by
    rw [← cpow_add _ _ yn,show s w-1+conj (s w-1) = -5 by
      simp only [s,ix,map_sub,map_mul,map_div₀,map_ofNat,map_one,conj_ofReal,conj_I];ring,
      cpow_neg,cpow_ofNat,one_div]
  rw [norm_phase w hh,M,M,map_mul,eq,← exp_conj,map_neg,map_mul,starRingEnd_self_apply,
    conj_ofReal,ofReal_mul (h*v),mul_cpow_ofReal_nonneg (by positivity) hy.le,
    ofReal_mul h v,mul_cpow_ofReal_nonneg hh.le hv.le,ofReal_mul h y,weight]
  simp only [neg_mul]
  conv_lhs => rw [show (h:ℂ)^(-s w) * (↑h*↑y) =
    (h:ℂ)^(-s w) * ↑h * ↑y by ring]
  rw [show (h:ℂ)^(-s w)*↑h=1/(h:ℂ)^(s w-1) from
    (eq_div_iff (cpow_ne_zero_iff.mpr (Or.inl hn))).mpr h₁]
  rw [show (y:ℂ)^(conj (s w-1)) = 1/(y:ℂ)^5/((y:ℂ)^(s w-1)) by
    apply (eq_div_iff (cpow_ne_zero_iff.mpr (Or.inl yn))).mpr
    rw [mul_comm,h₂]]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl hn),cpow_ne_zero_iff.mpr (Or.inl yn)]

def mono (w : ℝ) (i j : ℕ) (z : ℂ) (h v y : ℝ) :=
  weight w v y * (h*v*y:ℝ)^i * (y:ℂ)^j * exp (-z*(h*v*y:ℝ)) * exp (-z*y)

def sector (p : End) (z : ℂ) (h v y : ℝ) :=
  ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    coeff p z i * conj (coeff p (conj z) j) * mono p.w i j z h v y

lemma same_branch (p : End) (b : ℂ) (e : ℝ) {h v y : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hy : 0 < y) :
    (↑(h^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/h)) * ↑(h*y) *
      (p.k b e (h*v*y) * conj (p.k (conj b) e y)) = sector p (tilt b e) h v y := by
  have z : tilt (conj b) e = conj (tilt b e) := by simp [tilt]
  rw [expand,expand,z,map_mul,map_sum]
  simp only [map_mul,map_pow,conj_ofReal,sector,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold mono
  push_cast
  have h' := rescale p.w (tilt b e) hh hv hy
  push_cast at h'
  linear_combination (coeff p (tilt b e) i * conj (coeff p (conj (tilt b e)) j) *
    (↑h * ↑v * ↑y : ℂ)^i * (y:ℂ)^j)*h'


/-- Exact equality for the actual ordered part of the four-branch sum.
h*y is the Jacobian of x=h*v*y. -/
theorem commutator_eq (p : End) (a b e : ℝ) {h v y : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hv' : v < 1) (hy : 0 < y) :
    (↑(h^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/h)) * ↑(h*y) *
      commutator p p (1/h) a b e (h*v*y) y =
    ((b:ℂ)-a)*(sector p (tilt (-I) e) h v y - sector p (tilt I e) h v y) := by
  have hs : 1/h*(h*v*y) < y := by
    rw [show 1/h*(h*v*y) = v*y by field_simp]
    exact mul_lt_of_lt_one_left hy hv'
  rw [commutator,ite_eq_left hs,←same_branch p (-I) e hh hv hy,←same_branch p I e hh hv hy,
    map_neg,conj_I,neg_neg]
  ring

end Clock.InIn.Ordered
