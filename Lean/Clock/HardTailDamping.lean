module
public import Clock.HardTailSource
public import Clock.AbelAverage
/-! The quadratic forcing with damping on the real-time cutoff.
The tilt of the external polynomial is not needed. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private lemma damped_split (w : ℝ) (r j : ℂ) (e x : ℝ) (hx : 0 < x) :
    damping e x * sourceKernel w r 2 j x =
      (-I*j)^2*(InIn.M (s w+2) (tilt j e) x +
        (e+r*j)*InIn.M (s w+2+1) (tilt j e) x +
        (e*r*j)*InIn.M (s w+2+1+1) (tilt j e) x) := by
  rw [succM (s w+2+1) _ _ hx,succM _ _ _ hx,show s w+2=s w+1+1 by ring,
    succM _ _ _ hx,succM _ _ _ hx]
  simp only [damping,sourceKernel,InIn.M,tilt,show -(((e:ℂ)+j)*x) = -(e:ℂ)*x+ -(j*x) by ring,
    Complex.exp_add]
  ring

private lemma damped_eval (w : ℝ) (r j : ℂ) (hj : j.re = 0) (hi : j.im ≠ 0) :
    Evaluates (fun e a => ∫ x in a..a⁻¹, damping e x * sourceKernel w r 2 j x)
      (j^(-s w)*(-I)^2*Gamma (s w+2)*(1+r*(s w+2))) := by
  have h : 0 < (s w+2).re := by norm_num [s,ix]
  have h1 : 0 < (s w+2+1).re := by rw [add_re,one_re];linarith
  have h2 : 0 < (s w+2+1+1).re := by rw [add_re,one_re];linarith
  have d : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have t := (((abelTerm_eval h hj hi).add
    ((abelTerm_eval h1 hj hi).scalar (d.add_const (r*j)))).add
      ((abelTerm_eval h2 hj hi).scalar ((d.mul_const r).mul_const j))).scale ((-I*j)^2)
  have hn : j ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hi)
  rw [Gamma_add_one _ (ne_of_apply_ne Complex.re (by simpa using h.ne')),
    show -(s w+2+1) = -(s w+2)-1 by ring,cpow_sub _ _ hn,cpow_one,
    show -(s w+2) = -s w-2 by ring,cpow_sub _ _ hn,cpow_ofNat] at t
  simp only [zero_mul,add_zero,zero_add] at t
  convert t.congr (G := fun e a => ∫ x in a..a⁻¹, damping e x * sourceKernel w r 2 j x) ?_ using 1
  · field_simp
  intro e a ha hs
  have im (y : ℂ) : IntervalIntegrable (InIn.M y (tilt j e)) volume a a⁻¹ :=
    ((Mcont y _).mono (fun _ hx => pos ha hs hx)).intervalIntegrable
  unfold abelTerm
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (im _) ((im _).const_mul _),
    ← intervalIntegral.integral_add ((im _).add ((im _).const_mul _)) ((im _).const_mul _),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x hx => (damped_split w r j e x (pos ha hs hx)).symm

theorem forcing_damped (w : ℝ) (p q r : ℂ) :
    Evaluates (fun e a => ((∫ x in a..a⁻¹, damping e x * sourceKernel w r 2 (-I) x) -
      (∫ x in a..a⁻¹, damping e x * sourceKernel w r 2 I x))/(r*p*q))
      (sourceValue w p q r 2) := by
  have t := ((damped_eval w r (-I) (by simp) (by simp)).add
    ((damped_eval w r I (by simp) (by simp)).scale (-1))).map
      (fun x => x/(r*p*q)) (by fun_prop)
  simp only [neg_one_mul,← sub_eq_add_neg,(Iphase w).1,(Iphase w).2] at t
  convert t using 1
  unfold sourceValue Complex.sinh
  push_cast
  ring

end Clock.Bulk.SK
