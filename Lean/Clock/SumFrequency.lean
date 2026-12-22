module
public import Clock.AppendixB
public import Clock.FiniteBound

/-! The sum-frequency single-soft term. Only a polynomial bound on
the hard response is required. No leading saddle approximation of
that response is used for this frequency. -/
open Complex Filter Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper.AppendixB
open Bulk.SK

variable {c l m r t u : ℝ}

private lemma cubic_bound {w : ℝ} (hw : 0 < w) (r t u : ℂ) :
    (fun n : ℝ => Q (n*w) r t u) =O[atTop] (fun n : ℝ => n) := by
  have a := (BD.q_limit w hw r t u).sqrt.isBigO_one ℝ
  apply IsBigO.of_norm_left
  apply (a.mul (isBigO_refl (fun n : ℝ => n) atTop)).congr' _ _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [normSq_eq_norm_sq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hn.le,
      Real.sqrt_sq (norm_nonneg _),div_mul_cancel₀ _ hn.ne']
  · exact .of_forall fun _ => one_mul _

private lemma denom_bound (l m : ℝ) :
    (fun n : ℝ => (Δ (n*m) - ix (n*l))⁻¹) =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
  apply isBigO_of_le
  intro n
  have h : (1:ℝ) ≤ ‖Δ (n*m)-ix (n*l)‖ := by
    apply le_trans _ (abs_re_le_norm _)
    norm_num [Δ,ix]
  rw [norm_one,norm_inv]
  exact inv_le_one_of_one_le₀ h

private lemma hard_bound (hm : 0 < m) (hl : m < l)
    (hb : (fun n : ℝ => abel (triangleLine (n*l) (-(n*m)) r t u)) =O[atTop]
      (fun n : ℝ => n)) :
    (fun n : ℝ =>
      let z := Δ (n*m)
      let v := ix (n*l)
      let q := Q (n*l+n*m) r t u
      let H := abel (triangleLine (n*l) (-(n*m)) r t u)
      let d := (↑(1-c:ℝ) : ℂ)
      q+d*((4+3*v/z)*q-z*H)+d^2*(-4*v^2/(z*(z-v))*q+v^2/z*H))
      =O[atTop] (fun n : ℝ => n^3) := by
  have a : (fun _ : ℝ => (1:ℝ)) =O[atTop] (fun n : ℝ => n) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn.trans (le_abs_self n)
  have b : (fun n : ℝ => n) =O[atTop] (fun n => n*n) := by
    simpa using a.mul (isBigO_refl (fun n : ℝ => n) atTop)
  have i (x : ℝ) : (fun n : ℝ => ix (n*x)) =O[atTop] (fun n => n) := by
    have h : (fun n : ℝ => (n:ℂ)) =O[atTop] (fun n => n) :=
      isBigO_of_le _ fun _ => by simp
    apply (h.const_mul_left (ix x)).congr' _ EventuallyEq.rfl
    exact .of_forall fun _ => by simp [ix]; ring
  have z := ((isBigO_const_one ℝ (3/2:ℂ) _).trans a).add (i m)
  have z' : (fun n : ℝ => (Δ (n*m))⁻¹) =O[atTop] (fun _ => (1:ℝ)) := by
    simpa [ix] using denom_bound 0 m
  have q := cubic_bound (add_pos (hm.trans hl) hm) r t u
  simp only [mul_add] at q
  let d := (↑(1-c:ℝ):ℂ)
  have v := i l
  have w := ((v.const_mul_left 3).mul z')
  simp only [mul_one] at w
  have f := (((isBigO_const_one ℝ (4:ℂ) _).trans a).add w).mul q
  have g := ((v.pow 2).mul z')
  have j := ((v.pow 2).mul (z'.mul (denom_bound l m))).const_mul_left (-4)
  simp only [mul_one,pow_two] at g j
  have h := ((q.trans b).add ((f.sub (z.mul hb)).const_mul_left d)).trans
    (b.mul (isBigO_refl (fun n : ℝ => n) atTop))
  apply (h.add (((j.mul q).add (g.mul hb)).const_mul_left (d^2))).congr' _ _
  · exact .of_forall fun _ => by
      simp only [d,Δ,div_eq_mul_inv,mul_inv]
      ring
  · exact .of_forall fun _ => by ring

private lemma plus_of_bound (hm : 0 < m) (hl : m < l)
    (hb : (fun n : ℝ => abel (triangleLine (n*l) (-(n*m)) r t u)) =O[atTop]
      (fun n : ℝ => n)) (k : ℕ) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * coef c (n*l) (n*m) (-(n*m)) r t u) atTop (𝓝 0) := by
  have b : (fun n : ℝ => n^3) =O[atTop] (fun n : ℝ => (n:ℂ)^3) :=
    isBigO_of_le _ fun _ => by simp
  have a := (hard_bound (c:=c) hm hl hb).trans b
  have g := isBigO_refl (fun n : ℝ => (n:ℂ)^k * BD.g (n*l) (n*m) (n*m)) atTop
  have e := (g.mul a).trans_tendsto ((AppendixC.g_plus hl hm (k+3)).congr (fun n => by
    rw [pow_add];ring))
  have h := e.const_mul ((1-↑(1-c:ℝ))^2:ℂ)
  rw [mul_zero] at h
  apply h.congr
  intro n
  rw [coef,neg_neg,sub_neg_eq_add,softResult]
  ring

/-- The complex coefficient of the second frequency decays faster than
every power along the joint scaling ray with λ > μ. -/
theorem plus_rapid (hm : 0 < m) (hl : m < l) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) (k : ℕ) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * coef c (n*l) (n*m) (-(n*m)) r t u) atTop (𝓝 0) :=
  plus_of_bound hm hl (triangleLine_bound hm hl hr ht hu hs ar at' au) k

theorem plus_zero (hm : 0 < m) (hl : m < l) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Tendsto (fun n : ℝ => (n:ℂ) * coef c (n*l) (n*m) (-(n*m)) r t u) atTop (𝓝 0) := by
  simpa only [pow_one] using plus_rapid (c:=c) hm hl hr ht hu hs ar at' au 1

end Clock.Paper.AppendixB
