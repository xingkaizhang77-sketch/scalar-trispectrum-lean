module
public import Clock.RoutedSK
/-! Derivative mixing on the closed contour. Recover the homogeneous
correction rather than assigning it a boundary condition. -/
open Complex Filter Asymptotics Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

variable {k z t : ℂ} (w : Window z t) (L : Kernel k z)

private lemma initial_orthogonal (F : Wave) (hf : Reg F) (G : Wave) :
    bracket (w.solve (forward w L G) F hf) L.v L.dv w.a = 0 := by
  simp only [bracket,Window.solve,combine,left,intervalIntegral.integral_same,forward,
    add_zero,mul_zero,zero_add]
  ring

private lemma reverse_orthogonal (F : Wave) (hf : Reg F) (G : Wave) :
    bracket (w.solve (backward w L G) F hf) L.u L.du w.a = 0 := by
  simp only [bracket,Window.solve,combine,left,intervalIntegral.integral_same,backward,
    add_zero,mul_zero,zero_add]
  ring

def shiftBracket (U : Leg) (u v : Wave) (x : ℝ) :=
  (rate w U x * u x - (w.P*U.f) x * v x)/(x:ℂ)^2

private lemma bracket_shift (U : Leg) (A : Sol U.k z (charge w U)) (d l h : ℂ)
    (ht : t=l*I) (hh : h*(3-z-t)*(z-t)=1) (u v : Wave) (x : ℝ) :
    bracket (shiftSol w U A d l h ht hh) u v x =
      (1-d)*bracket A u v x + (-I*d*h)*shiftBracket w U u v x := by
  simp only [bracket,shiftSol,shifted,shiftBracket,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (U V : Leg) (A : Kernel U.k z)
def pastShift (x : ℝ) :=
  -A.u x*shiftBracket w U A.v A.dv w.a + A.v x*shiftBracket w V A.u A.du w.a
def futureShift (x : ℝ) :=
  A.v x*(shiftBracket w U A.u A.du w.b - shiftBracket w V A.u A.du w.b)

/-- Either branch can be first. With u,v exchanged and one sign
reversed, the formula applies to the other branch as well. -/
theorem shift_contour (hk : V.k=U.k) (d l h : ℂ)
    (ht : t=l*I) (hh : h*(3-z-t)*(z-t)=1) (x : ℝ) (hx : x < 0) :
    let G := w.solve (forward w A (charge w V)) _ (ccharge w U)
    (w.solve (forward w A (full w V d l h)) _ (cfull w U d l h)).f x =
      shifted w U G d h x + (-I*d*h)*(pastShift w U V A x + futureShift w U V A x) := by
  intro G
  let D : Kernel V.k z := hk.symm ▸ A
  have same : D.u = A.u ∧ D.du = A.du := by
    unfold D
    generalize U.k = j at A hk ⊢
    subst j
    exact ⟨rfl,rfl⟩
  let R := w.solve (backward w D (charge w U)) _ (ccharge w V)
  have E := bracket_diff (shiftSol w V R d l h ht hh) D.hu w.a w.b w.ha w.hb
  rw [bracket_shift,bracket_shift,show bracket R D.u D.du w.a = 0 from
    reverse_orthogonal w D _ _ _,mul_zero,zero_add] at E
  rw [same.1,same.2] at E
  have eq : bracket R A.u A.du w.b = bracket G A.u A.du w.b := by
    have gl := glue w D (charge w U) (charge w V) (ccharge w U) (ccharge w V)
    have d : D.v = A.v ∧ D.dv = A.dv := by
      unfold D
      generalize U.k = j at A hk ⊢
      subst j
      exact ⟨rfl,rfl⟩
    unfold bracket
    dsimp only [R]
    rw [gl.2.1,gl.2.2.2]
    simp only [G,Window.solve,combine,forward,same.1,same.2,d.1,d.2]
  rw [eq] at E
  have w1 : bracket G A.v A.dv w.a = 0 := initial_orthogonal w A _ _ _
  have fr := reconstruct w (forward w A (full w V d l h))
    (shiftSol w U G d l h ht hh) x hx
  refine fr.trans ?_
  simp only [forward]
  rw [bracket_shift,bracket_shift,w1,E]
  simp only [pastShift,futureShift,shiftSol]
  ring

private lemma controlled_cmp {a m : ℝ} (ha : a < 0) {f : Wave} (h : Controlled a f) :
    f =O[future] power (Δ m) := by
  obtain ⟨C,_,e⟩ := h
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with x hx hx'
  have hpos := neg_pos.mpr (mem_Iio.mp hx)
  rw [power,norm_cpow_eq_rpow_re_of_pos hpos,show (Δ m).re=3/2 by norm_num [Δ,ix],
    show (3:ℝ)/2=↑(3:ℕ)*((1:ℝ)/2) by norm_num,Real.rpow_natCast_mul hpos.le,
    ← Real.sqrt_eq_rpow]
  exact e x (le_of_lt hx') hx

lemma phase_bounded (l : ℝ) : bounded (power (ix l)) := by
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp hx))]
  simp [ix]

private lemma damped {m : ℝ} {f g : Wave} (h : f =O[future] power (Δ m)) (hg : quad g) :
    Tendsto (fun x : ℝ => (f x*g x)/(x:ℂ)^3) future (𝓝 0) := by
  have w : (fun x : ℝ => 1/(x:ℂ)^3) =O[future] (fun x : ℝ => 1/(x:ℂ)^3) :=
    isBigO_refl _ _
  have z : g =O[future] (fun x : ℝ => (x:ℂ)^2) := by
    rw [← isBigO_norm_right]
    simpa using hg.norm_right
  have b := ((h.mul z).mul w)
  simp only [← div_eq_mul_one_div] at b
  apply b.trans_tendsto
  apply (power_small m).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  field_simp

/-- The homogeneous correction coming from the upper endpoint of
the ordered derivative insertion vanishes at each fixed outer time. -/
theorem futureShift_zero {r m : ℝ} (l : ℝ) (D : Kernel r (Δ m)) (hm : m ≠ 0)
    (a : ℝ) (ha : a < 0) (x : ℝ) (s N : ℂ) (hs : s^2=1) :
    Tendsto (fun b : ℝ => if hb : b < 0 then
      futureShift ((Cutoffs.mk a b ha hb).window l m) (light r s N hs)
        (light r (-s) N (by simpa using hs)) D x else 0) future (𝓝 0) := by
  let V := light r (-s) N (by simpa using hs)
  let U := light r s N hs
  have f := light_jet r s N hs
  have g := light_jet r (-s) N (by simpa using hs)
  have diff : quad (fun b => U.f b-V.f b) := by
    simpa [U,V] using f.value.sub g.value
  have rateJ := quad.times ((diff.const_mul_left (ix l)).add (f.slope.sub g.slope)) (phase_bounded l)
  have valueJ := diff.times (phase_bounded l)
  obtain ⟨hu,hd⟩ := free_control D.hu hm a
  have e := ((damped (controlled_cmp (m := m) ha hu) rateJ).sub
    (damped (controlled_cmp (m := m) ha hd) valueJ)).const_mul (D.v x)
  rw [sub_zero,mul_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [dite_eq_left (mem_Iio.mp hb)]
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp hb).ne
  simp only [futureShift,shiftBracket,rate,Cutoffs.window,logDeriv,Pi.mul_apply,U,V]
  field_simp
  ring
end Clock.Bulk
