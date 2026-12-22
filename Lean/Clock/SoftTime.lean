module
public import Clock.SoftMixing
/-! Real-time soft vertex. With x = -kη and z = ε ∓ i the Schläfli
kernel contains exp(-zx) K_{iμ}(zx). Continue in s before sending ε to 0. -/
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

def integrand (s : ℂ) (m : ℝ) (z : ℂ) (x : ℝ) :=
  (1/2:ℂ)* ∫ t in Ioo (0:ℝ) 1, ker s m z t x

def softTime (s : ℂ) (m : ℝ) (z : ℂ) :=
  ∫ x in Ioi (0:ℝ), (1+z*x)*integrand s m z x

lemma tilted {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    (∫ x in Ioi (0:ℝ), integrand s m z x) = z^(-s)*moment s m := by
  have e : ∀ x : ℝ, (x:ℂ)^(s-1)*radial m x = integrand s m 1 x := by
    intro x
    simp only [radial,integrand,ker,mul_one,InIn.M,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    ring
  simp_rw [moment,e,integrand,integral_const_mul]
  have o : 0 < (1:ℂ).re := by simp
  rw [← integral_integral_swap (fubini hs m hz),← integral_integral_swap (fubini hs m o),
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [inner hs m hz ht,inner hs m o ht,one_cpow]
  ring

def extended (s : ℂ) (m : ℝ) (z : ℂ) := z^(-s)*cont s m

lemma integral_eq {s z : ℂ} (hs : 0 < s.re) (m : ℝ) (hz : 0 < z.re) :
    softTime s m z = extended s m z := by
  have hs' : 0 < (s+1).re := by simp;linarith
  have h {w : ℂ} (hw : 0 < w.re) :
      IntegrableOn (integrand w m z) (Ioi 0) :=
    (fubini hw m hz).integral_prod_right.const_mul (1/2:ℂ)
  have he : softTime s m z = ∫ x in Ioi (0:ℝ), integrand s m z x+z*integrand (s+1) m z x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hn := ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
    have e : integrand (s+1) m z x = x*integrand s m z x := by
      simp only [integrand,ker,InIn.M,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      rw [show s+1-1=s-1+1 by ring,cpow_add _ _ hn,cpow_one]
      ring
    dsimp only
    rw [e]
    ring
  have hn : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  rw [he,integral_add (h hs) ((h hs').const_mul z),integral_const_mul,tilted hs m hz,
    tilted hs' m hz,extended,continues hs m,neg_add,cpow_add _ _ hn,cpow_neg z 1,cpow_one]
  field_simp

lemma analytic {s z : ℂ} (hs : -2 < s.re) (m : ℝ) (hz : 0 < z.re)
    (hd : denom s m ≠ 0) : DifferentiableAt ℂ (fun w => extended w m z) s := by
  have hn : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  apply DifferentiableAt.mul _ (holomorphic hs m hd)
  simp only [cpow_def_of_ne_zero hn]
  fun_prop

def branch (l m : ℝ) (j : ℂ) (ε : ℝ) :=
  Complex.exp (j*Real.pi/4)/(2*S)*extended (a l) m (InIn.tilt j ε)

def softSK (l m y ε : ℝ) :=
  conj (late (-y))*branch l m (-I) ε - late y*branch l m I ε

lemma abel (l m : ℝ) (j : ℂ) (hj : j.im ≠ 0) :
    Tendsto (branch l m j) (𝓝[>] 0) (𝓝 (Complex.exp (j*Real.pi/4)/(2*S)*
        (j^(-a l)*cont (a l) m))) := by
  have h : ContinuousAt (fun z : ℂ => z^(-a l)*cont (a l) m) j :=
    (continuousAt_id.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inr hj))).mul
      continuousAt_const
  apply Tendsto.const_mul
  apply h.tendsto.comp
  simpa using! ((continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

lemma soft_eval (l m y : ℝ) (hl : 0 < l) :
    Tendsto (softSK l m y) (𝓝[>] 0) (𝓝 (g l m y)) := by
  have e := ((abel l m (-I) (by simp)).const_mul (conj (late (-y)))).sub
    ((abel l m I (by simp)).const_mul (late y))
  rw [show a l = s (-l) by simp [s,a,ix];ring, (InIn.Iphase (-l)).2,
    (InIn.Iphase (-l)).1,← show a l = s (-l) by simp [s,a,ix];ring] at e
  have p : Complex.exp (-I*Real.pi/4)*Complex.exp (-InIn.angle (-l)) =
      Complex.exp (1*Real.pi*l/2) := by
    rw [← Complex.exp_add];congr 1;unfold InIn.angle;push_cast;ring
  have q : Complex.exp (I*Real.pi/4)*Complex.exp (InIn.angle (-l)) =
      Complex.exp (-1*Real.pi*l/2) := by
    rw [← Complex.exp_add];congr 1;unfold InIn.angle;push_cast;ring
  rw [← mix_eq l m y hl,mix,ray,ray,← p,← q]
  convert e using 2
  · rfl
  ring

open InIn
lemma joined (α d l m y : ℝ) (H r t u : ℂ) (ha : α ≠ 0) (hl : 0 < l)
    (hy : y^2=m^2) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hs : r+t+u=1) :
    Evaluates (fun ε => trispectrum α d l m y (softSK l m y ε) H r t u ε)
      (softResult d (ix l) (Δ y) (g l m y) (Q (l+y) r t u) H) ∧
    Evaluates (fun ε => bispectrum α d l m y (softSK l m y ε) ε)
      ((1-(d:ℂ))*g l m y*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y))) := by
  have h : Evaluates (fun ε _ => softSK l m y ε) (g l m y) :=
    ⟨_,fun _ _ => tendsto_const_nhds,soft_eval l m y hl⟩
  obtain ⟨f,b⟩ := soft α d l m y 1 H r t u ha hy hr ht hu hs
  constructor
  · rw [show softResult d (ix l) (Δ y) (g l m y) (Q (l+y) r t u) H =
      g l m y * softResult d (ix l) (Δ y) 1 (Q (l+y) r t u) H by unfold softResult;ring]
    apply (h.mul f).congr
    intros
    simp only [trispectrum,softGraphs]
    ring
  · rw [show (1-(d:ℂ))*g l m y*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y)) =
        g l m y*((1-(d:ℂ))*1*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y))) by ring]
    apply (h.mul b).congr
    intros
    simp only [bispectrum]
    ring
end Clock.BD
