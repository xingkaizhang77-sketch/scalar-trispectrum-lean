module
public import MWZ.ExchangeMain

/-! Unequal hard legs. Evaluation is performed at their actual energies.
The only late subtraction is the constant term of the light polynomial.
The factors x²,x³,x⁴ are absolutely integrable at the upper time boundary. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.Spectrum

def powerTerm (z j : ℂ) : InIn.Reg := fun e r =>
  ∫ x in r..r⁻¹, damping e x * InIn.M z j x

lemma m_shift (z j : ℂ) {x : ℝ} (hx : 0<x) (n : ℕ) :
    InIn.M (z+n) j x = InIn.M z j x * (x:ℂ)^n := by
  rw [InIn.M,InIn.M,show z+n-1=z-1+n by ring,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
    cpow_natCast]
  ring

lemma uIcc_subset_Ioi {r t : ℝ} (hr : 0<r) (ht : 0<t) : uIcc r t ⊆ Ioi (0:ℝ) :=
  fun _ hx => (lt_min hr ht).trans_le hx.1

lemma m_int (z j : ℂ) (e : ℝ) {r : ℝ} (hr : 0<r) :
    IntervalIntegrable (fun x => damping e x * InIn.M z j x) volume r r⁻¹ := by
  exact (((show Continuous (damping e) by unfold damping; fun_prop).continuousOn.mul
    (Mcont z j)).mono (uIcc_subset_Ioi hr (inv_pos.mpr hr))).intervalIntegrable

lemma power_eval {z j : ℂ} (hz : 0<z.re) (hj : j.re=0) (hi : j.im≠0) :
    Evaluates (powerTerm z j) (j^(-z)*Gamma z) := by
  have l : Tendsto (fun e:ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have d := (abelTerm_eval hz hj hi).add
    (Evaluates.scalar (abelTerm_eval (s:=z+1) (by simp; linarith) hj hi) l)
  rw [zero_mul,add_zero] at d
  apply d.congr
  intro e r hr _
  have t (b : ℂ) : IntervalIntegrable (InIn.M b (tilt j e)) volume r r⁻¹ := ((Mcont b (tilt j e)).mono
    (uIcc_subset_Ioi hr (inv_pos.mpr hr))).intervalIntegrable
  rw [abelTerm,abelTerm,powerTerm,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (t z) ((t _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  have u := m_shift z (tilt j e) (uIcc_subset_Ioi hr (inv_pos.mpr hr) hx) 1
  rw [Nat.cast_one,pow_one] at u
  dsimp only
  rw [u,InIn.M,InIn.M,damping,tilt,add_mul,neg_add,exp_add]
  ring

def energy (a : Bool) (k l : ℝ) := Moving.phase a * ((k:ℂ)+l)
def front (a : Bool) (k l : ℝ) := Moving.phase a * extNorm k * extNorm l
def second (p : Model) (q a : Bool) (k l d : ℝ) :=
  plainCoef p * (Moving.phase a*k) * (Moving.phase a*l) - gradCoef p q * d
def third (p : Model) (q a : Bool) (k l d : ℝ) := -gradCoef p q * d * energy a k l
def fourth (p : Model) (q a : Bool) (k l d : ℝ) :=
  -gradCoef p q * ((k:ℂ)^2*l^2 + d*(Moving.phase a*k)*(Moving.phase a*l))

def momentReg (p : Model) (q a : Bool) (v k l d : ℝ) : InIn.Reg :=
  let j := energy a k l
  let w := freq p q+v
  fun e r => front a k l *
    (plainCoef p * dressed w (fun x => 1+x) j e r +
      second p q a k l d * powerTerm (s w+2) j e r +
      third p q a k l d * powerTerm (s w+3) j e r +
      fourth p q a k l d * powerTerm (s w+4) j e r)

def momentValue (p : Model) (q a : Bool) (v k l d : ℝ) :=
  let j := energy a k l
  let w := freq p q+v
  let b (z : ℂ) := j^(-z)*Gamma z
  front a k l *
    (plainCoef p * InIn.value w 0 0 j + second p q a k l d * b (s w+2) +
      third p q a k l d * b (s w+3) + fourth p q a k l d * b (s w+4))

lemma axis (a : Bool) {k l : ℝ} (hk : 0<k) (hl : 0<l) :
    (energy a k l).re=0 ∧ (energy a k l).im≠0 := by
  cases a <;> simp [energy,Moving.phase,MWZ.sign] <;> linarith

theorem direct_eval (p : Model) (q a : Bool) (v : ℝ) {k l : ℝ} (d : ℝ)
    (hk : 0<k) (hl : 0<l) : Evaluates (momentReg p q a v k l d) (momentValue p q a v k l d) := by
  obtain ⟨h,t⟩ := axis a hk hl
  have u := dressed_eval (freq p q+v) (fun x => 1+x) 0 0 _ h t (by intro;ring)
  exact (((((u.scale (plainCoef p)).add ((power_eval (z:=s (freq p q+v)+2)
    (by norm_num [s,ix]) h t).scale _)).add ((power_eval (z:=s (freq p q+v)+3)
    (by norm_num [s,ix]) h t).scale _)).add ((power_eval (z:=s (freq p q+v)+4)
    (by norm_num [s,ix]) h t).scale _))).scale _

theorem direct_cont (p : Model) (q a : Bool) (v : ℝ) {k l d : ℝ → ℝ} {R : ℝ}
    (hR : 0<R) (hk : Tendsto k pos0 (𝓝 R)) (hl : Tendsto l pos0 (𝓝 R))
    (hd : Tendsto d pos0 (𝓝 (-R^2))) :
    Tendsto (fun t => momentValue p q a v (k t) (l t) (d t)) pos0
      (𝓝 (momentValue p q a v R R (-R^2))) := by
  have i := continuous_ofReal.continuousAt.tendsto.comp hk
  have j := continuous_ofReal.continuousAt.tendsto.comp hl
  have g := continuous_ofReal.continuousAt.tendsto.comp hd
  have w : Tendsto (fun t => energy a (k t) (l t)) pos0 (𝓝 (energy a R R)) :=
    (i.add j).const_mul _
  have b (z : ℂ) := ((hasDerivAt_id' (energy a R R)).cpow_const (c:=z)
    (mem_slitPlane_iff.mpr (.inr (axis a hR hR).2))).continuousAt.tendsto.comp w
  have u := ofReal_ne_zero.mpr hR.ne'
  have t : Tendsto (fun x => front a (k x) (l x)) pos0 (𝓝 (front a R R)) :=
    ((tendsto_const_nhds.div ((i.pow 3).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 3 u))).const_mul _).mul
      (tendsto_const_nhds.div ((j.pow 3).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 3 u)))
  unfold momentValue InIn.value second third fourth
  exact t.mul ((((((b _).mul_const _).mul_const _).const_mul _).add
    ((((i.const_mul _).const_mul _).mul (j.const_mul _) |>.sub (g.const_mul _)).mul
      ((b _).mul_const _))).add (((g.const_mul _).mul w).mul ((b _).mul_const _)) |>.add
      (((((i.pow 2).mul (j.pow 2)).add ((g.mul (i.const_mul _)).mul (j.const_mul _))).const_mul _).mul
        ((b _).mul_const _)))
end MWZ.General
