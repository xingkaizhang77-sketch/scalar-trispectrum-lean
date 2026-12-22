module
public import MWZ.ExchangeAbelRoot
public import MWZ.ExchangeAbelUnit
/-! Differentiate the physical soft line at finite q. The leading powers
solve the zero-momentum homogeneous equation, so their finite-q source
is exactly q² t² times those powers. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Window MWZ.External MWZ.Spectrum
variable {D : ℂ} {U V B : Wave} {q t : ℝ}
    {p : Model} {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)

lemma dilate (d : Equation 1 D U V B) (hq : 0<q) (A : ℂ) :
    Equation q D (fun t => U (q*t)/A) (fun t => q*V (q*t)/A) (fun t => B (q*t)/A) := by
  constructor
  · intro x hx
    apply (((d.first _ (mul_neg_of_pos_of_neg hq hx)).scomp x
      ((hasDerivAt_id' x).const_mul q)).div_const A).congr_deriv
    rw [real_smul,mul_one]
  · intro x hx
    apply ((((d.second _ (mul_neg_of_pos_of_neg hq hx)).scomp x
      ((hasDerivAt_id' x).const_mul q)).const_mul (q:ℂ)).div_const A).congr_deriv
    simp only [real_smul,mul_one,potential,ofReal_mul,one_mul]
    have h := ofReal_ne_zero.mpr hq.ne'
    field_simp

lemma harmonicDE (p : Model) (v : ℝ) (hv : v^2=p.m^2) (q : ℝ) :
    Equation q (Δ p.m) (harmonic p v q)
      (fun t => tone v q * (Triad.factor p v * ((Δ v)*Bulk.power (Δ v) t/t)))
      (fun t => ((q:ℂ)*t)^2 * harmonic p v q t) := by
  constructor
  · exact fun _ hx => ((power_deriv _ _ hx).const_mul _).const_mul _
  intro x hx
  have hn := ofReal_ne_zero.mpr hx.ne
  apply (((((power_deriv (Δ v) x hx).const_mul (Δ v)).div
    (dreal x) hn).const_mul (Triad.factor p v)).const_mul (tone v q)).congr_deriv
  have t : Δ p.m*(3-Δ p.m) = Δ v*(3-Δ v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl
    · rfl
    simp only [Δ,ix,ofReal_neg]
    ring
  simp only [harmonic,potential,t]
  field_simp
  ring

lemma Equation.sub {f g h : Wave} (d : Equation q D U V B) (e : Equation q D f g h) :
    Equation q D (fun t => U t - f t) (fun t => V t - g t) (fun t => B t - h t) := by
  refine ⟨fun x hx => (d.first x hx).sub (e.first x hx),?_⟩
  intro x hx
  apply ((d.second x hx).sub (e.second x hx)).congr_deriv
  ring

lemma scaled_error (p : Model) (a : Bool) (P : Bool → Wave) (hq : 0<q) (ht : t<0) :
    SoftRetarded.softError p.l p.m p.c (P a) q t =
      (P a (q*t) - SoftRetarded.localTerm (-p.l) p.m I (extNorm 1) (q*t))/(q:ℂ)^(3/2:ℂ) -
        harmonic p p.m q t - harmonic p (-p.m) q t := by
  have ht' := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  have hq' := ofReal_ne_zero.mpr hq.ne'
  have w : Bulk.power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr (.inl ht')
  have f : (q:ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hq')
  have m (v : ℝ) : Bulk.power (Δ v) t = Bulk.power (3/2) t * Bulk.power (ix v) t :=
    cpow_add _ _ ht'
  rw [SoftRetarded.softError_eq _ _ _ _ hq ht,SoftRetarded.gap,
    SoftRetarded.power_scaled hq ht]
  simp only [SoftRetarded.oscillations,neg_one_mul,← mul_neg,ofReal_mul,
    mul_cpow_ofReal_nonneg hq.le (neg_pos.mpr ht).le,harmonic,m,Triad.factor,tone]
  change Bulk.power (3/2) t * (_ - _ * (_ * (_ * Bulk.power (ix p.m) t) +
    _ * (_ * Bulk.power (ix (-p.m)) t))) = _
  field_simp
  ring

include hp ha in
theorem physical_DE (a : Bool) (hq : 0<q) :
    ∃ V : Wave, Equation q (Δ p.m) (SoftRetarded.softError p.l p.m p.c (P a) q) V
      (errorSource p a q) := by
  obtain ⟨V,d⟩ := unitDE hp ha a
  have b := ((dilate d hq ((q:ℂ)^(3/2:ℂ))).sub (harmonicDE p p.m rfl q)).sub
    (harmonicDE p (-p.m) (neg_sq p.m) q)
  refine ⟨fun t => q * V (q*t)/(q:ℂ)^(3/2:ℂ) - tone p.m q * (Triad.factor p p.m *
    (Δ p.m * Bulk.power (Δ p.m) t / t)) - tone (-p.m) q * (Triad.factor p (-p.m) *
      (Δ (-p.m) * Bulk.power (Δ (-p.m)) t / t)),?_,?_⟩
  · intro x hx
    exact (b.first x hx).congr_of_eventuallyEq ((eventually_lt_nhds hx).mono
      fun _ ht => scaled_error p a P hq ht)
  · intro x hx
    rw [scaled_error p a P hq hx]
    apply (b.second x hx).congr_deriv
    simp only [errorSource,Pi.sub_apply]
    ring

lemma actual_force (p : Model) (a : Bool) : Forcing (ix p.l) (errorSource p a) := by
  have h := ((root_forcing p a).plus
    (((harmonic_forcing p p.m).plus (harmonic_forcing p (-p.m))).scale (-1)))
  apply h.rephase
  intro q _ x _
  rw [errorSource,root]
  ring

include hp ha in
theorem prepared : Prepared p P := by
  intro n a K v hK d hv
  choose! V g using fun q hq => physical_DE hp ha a (q := q) hq
  obtain ⟨_,e⟩ := soft_growth hp a
  exact hierarchy g e (actual_force p a) hK d (by simp [ix]) hv n
end MWZ.ExchangeAbel
