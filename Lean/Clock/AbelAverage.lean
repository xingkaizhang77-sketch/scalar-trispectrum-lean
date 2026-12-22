module
public import Clock.RoutedSK
/-! Abel averaging on the *past cutoff*. This keeps the heavy equation
and all light legs unchanged on each real, finite time interval. -/
open Complex Set Filter MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.InIn

def damping (e x : ℝ) : ℂ := exp (-(e:ℂ)*x)*(1+(e:ℂ)*x)
def weightAt (e x : ℝ) : ℂ := (e:ℂ)^2*x*exp (-(e:ℂ)*x)

def average (e a : ℝ) (F : Wave) :=
  damping e a⁻¹ * F a⁻¹ + ∫ t in a..a⁻¹, weightAt e t * F t

lemma damping_deriv (e x : ℝ) : HasDerivAt (damping e) (-weightAt e x) x := by
  apply (((dreal x).const_mul (-(e:ℂ))).cexp.mul
    (((dreal x).const_mul (e:ℂ)).const_add 1)).congr_deriv
  unfold weightAt
  ring

/-- The survival function of the averaging weight multiplies the
integrand. Both physical time cutoffs are finite in this identity. -/
theorem average_integral (e a : ℝ) (g : Wave) (ha : 0 < a) (hs : a < 1)
    (hg : ContinuousOn g (Ioi 0)) :
    average e a (fun t => ∫ x in a..t, g x) =
      ∫ x in a..a⁻¹, damping e x * g x := by
  let F : Wave := fun t => ∫ x in a..t, g x
  have h (t : ℝ) (ht : t ∈ uIcc a a⁻¹) : HasDerivAt F (g t) t := by
    have p : 0 < t := pos ha hs ht
    have c : uIcc a t ⊆ Ioi 0 := fun _ hx => (lt_min ha p).trans_le hx.1
    exact intervalIntegral.integral_hasDerivAt_right (hg.mono c).intervalIntegrable
      (hg.stronglyMeasurableAtFilter isOpen_Ioi t p) (hg.continuousAt (Ioi_mem_nhds p))
  have e1 : ContinuousOn F (uIcc a a⁻¹) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  have e2 : Continuous (weightAt e) := by unfold weightAt; fun_prop
  have e3 : Continuous (damping e) := by unfold damping; fun_prop
  have w := (e2.continuousOn.mul e1).intervalIntegrable (μ := volume)
  have d := (e3.continuousOn.mul (hg.mono (fun x hx => pos ha hs hx :
    uIcc a a⁻¹ ⊆ Ioi 0))).intervalIntegrable (μ := volume)
  have der (t : ℝ) (ht : t ∈ uIcc a a⁻¹) : HasDerivAt (damping e * F)
      (damping e t * g t - weightAt e t * F t) t := by
    apply ((damping_deriv e t).mul (h t ht)).congr_deriv
    ring
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt der (d.sub w)
  change IntervalIntegrable (fun t => damping e t*g t) volume a a⁻¹ at d
  change IntervalIntegrable (fun t => weightAt e t*F t) volume a a⁻¹ at w
  rw [intervalIntegral.integral_sub d w,Pi.mul_apply,Pi.mul_apply,
    show F a = 0 from intervalIntegral.integral_same, mul_zero,sub_zero] at q
  exact (eq_sub_iff_add_eq.mp q.symm)

theorem average_ext (e a : ℝ) (ha : 0 < a) (hs : a < 1) {F G : Wave}
    (h : ∀ t : ℝ, 0 < t → F t = G t) : average e a F = average e a G := by
  unfold average
  rw [h _ (inv_pos.mpr ha)]
  congr 1
  exact intervalIntegral.integral_congr fun t ht => congrArg _ (h t (pos ha hs ht))

def abelTerm (s : ℂ) (j : ℂ) : Reg :=
  fun e a => ∫ x in a..a⁻¹, M s (tilt j e) x

lemma abelTerm_eval {s j : ℂ} (hs : 0 < s.re) (hj : j.re=0) (hi : j.im ≠ 0) :
    Evaluates (abelTerm s j) (j^(-s)*Gamma s) := by
  refine ⟨fun e => tilt j e ^ (-s)*Gamma s, fun e he => time_limit hs
    (by simp [tilt,hj,he]) tendsto_id tendsto_inv_nhdsGT_zero,?_⟩
  have h : ContinuousAt (fun z : ℂ => z^(-s)*Gamma s) j :=
    (continuousAt_id.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inr hi))).mul continuousAt_const
  apply h.tendsto.comp
  simpa using! ((continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

lemma Evaluates.scalar {f : Wave} {v x : ℂ} {G : Reg}
    (hg : Evaluates G x) (hf : Tendsto f (𝓝[>] 0) (𝓝 v)) :
    Evaluates (fun e a => f e * G e a) (v*x) :=
  Evaluates.mul (F := fun e _ => f e) ⟨f,fun _ _ => tendsto_const_nhds,hf⟩ hg


def dressed (w : ℝ) (p : ℂ → ℂ) (j : ℂ) : Reg := fun e a =>
  (∫ x in a..a⁻¹, damping e x * vertex w p j x) + (a:ℂ)^s w / s w

private def c₂ (A j : ℂ) (e : ℝ) := A*(j^2-(tilt j e)^2)+e*j
private def c₃ (A B j : ℂ) (e : ℝ) := B*(j^3-(tilt j e)^3)+e*A*j^2
private def c₄ (B j : ℂ) (e : ℝ) := e*B*j^3

private lemma expand (w : ℝ) (p : ℂ → ℂ) (A B j : ℂ) (hp : ∀ t, p t = 1+t+A*t^2+B*t^3)
    (e x : ℝ) (hx : 0 < x) :
    damping e x * vertex w p j x = vertex w p (tilt j e) x +
      c₂ A j e * M (s w+2) (tilt j e) x + c₃ A B j e * M (s w+2+1) (tilt j e) x +
      c₄ B j e * M (s w+2+1+1) (tilt j e) x := by
  have k : exp (-(tilt j e*x)) = exp (-(e:ℂ)*x)*exp (-(j*x)) := by
    rw [← exp_add]; congr 1; unfold tilt; ring
  simp only [vertex,hp,show s w+2=s w+1+1 by ring,succM _ _ _ hx]
  simp only [M,k,damping,c₂,c₃,c₄]
  unfold tilt
  ring

theorem dressed_eval (w : ℝ) (p : ℂ → ℂ) (A B j : ℂ) (hj : j.re = 0) (hi : j.im ≠ 0)
    (hp : ∀ t, p t = 1+t+A*t^2+B*t^3) : Evaluates (dressed w p j) (value w A B j) := by
  have h₂ : Tendsto (c₂ A j) (𝓝[>] 0) (𝓝 0) := by
    have d : Continuous (c₂ A j) := by unfold c₂ tilt; fun_prop
    simpa [c₂,tilt] using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₃ : Tendsto (c₃ A B j) (𝓝[>] 0) (𝓝 0) := by
    have d : Continuous (c₃ A B j) := by unfold c₃ tilt; fun_prop
    simpa [c₃,tilt] using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₄ : Tendsto (c₄ B j) (𝓝[>] 0) (𝓝 0) := by
    have d : Continuous (c₄ B j) := by unfold c₄; fun_prop
    simpa [c₄] using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have v := (((evaluate w p A B j hj hi hp).add
    ((abelTerm_eval (s := s w+2) (by norm_num [s,ix]) hj hi).scalar h₂)).add
    ((abelTerm_eval (s := s w+2+1) (by norm_num [s,ix]) hj hi).scalar h₃)).add
    ((abelTerm_eval (s := s w+2+1+1) (by norm_num [s,ix]) hj hi).scalar h₄)
  simp only [zero_mul,add_zero] at v
  apply v.congr
  intro e a ha hs
  have i (y : ℂ) : IntervalIntegrable (M y (tilt j e)) volume a a⁻¹ :=
    ((Mcont _ _).mono (fun _ hx => pos ha hs hx)).intervalIntegrable
  have k : IntervalIntegrable (vertex w p (tilt j e)) volume a a⁻¹ :=
    (((Mcont _ _).mono (fun _ hx => pos ha hs hx : uIcc a a⁻¹ ⊆ Ioi 0)).mul
      (show Continuous (fun x : ℝ => p (tilt j e*x)) by simp_rw [hp];fun_prop).continuousOn).intervalIntegrable
  have z : ∀ x ∈ uIcc a a⁻¹, _ := fun x hx => expand w p A B j hp e x (pos ha hs hx)
  unfold dressed hard fp abelTerm
  rw [intervalIntegral.integral_congr z,
    intervalIntegral.integral_add ((k.add ((i _).const_mul _)).add ((i _).const_mul _)) ((i _).const_mul _),
    intervalIntegral.integral_add (k.add ((i _).const_mul _)) ((i _).const_mul _),
    intervalIntegral.integral_add k ((i _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  ring

end Clock.InIn
