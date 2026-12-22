module
public import Clock.AppendixA
public import Clock.CommonShift
public import Clock.FiniteMatch
public import Clock.FiniteBound
public import Clock.Attractor
public import Clock.Oscillators
public import Clock.Canonical
public import Clock.UniformSoft
public import Clock.Waveforms
public import Clock.Dips
public import Clock.Derivative
public import Clock.Interference
public import Clock.Green
public import Clock.Phase
public import Clock.Normalize

/-! The statements in section 6. l=λ, m=μ, d=1−c.
The time integrals use the Abel prescription specified by InIn.Evaluates.
Only the leading resonant formulas require l>m.
The main results table in README.md lists the equation numbers and momentum ratios. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock
open InIn

/-- From the four in-in assignments with the commutator separated to the local
and nonlocal signals. The last implication specializes to resonance. -/
theorem collapsed_clock (α c l m : ℝ) (hα : α ≠ 0) (hm : 0 < m) :
    let d := 1-c
    (∀ x : ℝ, ∃ p : Wave, HasDerivAt (driven α l m) (p x) x ∧
      HasDerivAt p ((α:ℂ)*Complex.exp (ix l*x) - 3*p x -
      ((m:ℂ)^2+9/4)*driven α l m x) x) ∧
    (∀ (i j : ℝ) (k : ℂ) (S K K' G G' F : Wave),
      Modes i j (Δ m) k S K K' G G' F →
        (-2*Δ m)*(∫ x in i..j, lhs S K' G x) = (∫ x in i..j, rhs S K F x) +
          (flux (Δ m) S K K' G G' j - flux (Δ m) S K K' G G' i)) ∧
    (∀ (L : ℝ) (X : ℂ), Evaluates (fromContour α d l m L X)
      (↑(clockSum l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m))):ℂ)) ∧
    (∀ L : ℝ, Evaluates (directPair (l-m) L) (↑(leading (l-m) L*correction (l-m)):ℂ) ∧
      |leading (l-m) L*correction (l-m)-leading (l-m) L| ≤ Real.pi/4*tolerance (l-m)) ∧
    (∀ L : ℝ, Evaluates (origPair α c l m L)
      (↑(leading (l-m) L*correction (l-m)*origWeight c l m):ℂ)) ∧
    (∀ ρ σ L : ℝ, radius (l-m) (-m) ρ < 1 → radius (l-m) (-m) σ < 1 →
      let u := allowance (l-m) (-m) ρ (1/4) 0
      let v := allowance (l-m) (-m) σ (1/4) 0
      |correctedPair (l-m) (-m) ρ σ L - leading (l-m) L| ≤
        2*growth (l-m)*(‖J (l-m)‖*v+u*‖J (l-m)‖+u*v)+Real.pi/4*tolerance (l-m)) ∧
    envelope l m = decay m^2*(Real.pi/8)^2*ratio (l-m)*ratio (l+m) ∧
    (m < l →
      |correction (l-m)*origWeight c l m - original d l m ^ 2| ≤
        c^2*(tolerance (l-m)+(9/4)/(l+m)^2) ∧
      (Tendsto (fun n : ℝ => cosineCoeff d (n*l) (n*m)) atTop (𝓝 (amplitude d l m ^ 2)) ∧
       Tendsto (fun n : ℝ => envelope (n*l) (n*m) / decay (n*m)^2)
         atTop (𝓝 ((Real.pi/8)^2))) ∧
      (graphs (direct d l m) (mixed d l m) = amplitude d l m ^ 2 ∧
       graphs (original d l m) (original d l m * insertion d l m) = amplitude d l m ^ 2 ∧
       direct 1 l m + mixed 1 l m = 0) ∧
      (∀ Λ K R prodK : ℝ, 0 < Λ → 0 < K → 0 < R → 0 < prodK →
        shape4 (l*Λ) prodK (K+K*R)
          (Real.pi*α^2/(128*m*Λ^4)*(√(K*(K*R)))^3/prodK^3*
            graphs (direct d l m) (mixed d l m)) =
        Real.pi*l^2/(16*m)*(α/Λ)^2*amplitude d l m ^ 2*(8*(√R)^3/(1+R)^3))) := by
  intro d
  refine ⟨background α l m, fun _ _ _ _ _ _ _ _ _ h => green h,
    fun L X => contour_eval α d l m L X hα, direct_result (l-m),
    fun L => orig_exact α c l m L hα,
    fun ρ σ L => pair_bound (l-m) (-m) ρ σ L (abs_pos.mpr (neg_ne_zero.mpr hm.ne')),
    (weights l m hm).2.2, fun hl =>
    ⟨orig_error c l m hm hl,largeMass d l m hm hl, both_bases d hl hm, ?_⟩⟩
  intro Λ K R prodK hΛ hk hr hprod
  rw [collapsedShape _ _ _ _ _ _ _ _ (hm.trans hl) hm hΛ hk hr hprod, (both_bases d hl hm).1]

/-- Both frequencies y=±μ and the squeezed bispectrum. The single-soft
limit sums the four measured diagrams on a nondegenerate hard triangle. -/
theorem soft_clocks (α c l m : ℝ) (hα : α ≠ 0) (hm : 0 < m) :
    let d := 1-c
    (∀ s z : ℂ, 0 < s.re → 0 < z.re → BD.softTime s m z = BD.extended s m z) ∧
    (∀ s z : ℂ, -2 < s.re → 0 < z.re → BD.denom s m ≠ 0 →
      DifferentiableAt ℂ (fun w => BD.extended w m z) s) ∧
    (∀ y : ℝ, 0 < l → y^2=m^2 →
      Tendsto (BD.softSK l m y) (𝓝[>] 0) (𝓝 (BD.g l m y)) ∧
      Tendsto (BD.dotSK α d l m y) (𝓝[>] 0) (𝓝 (-(d:ℂ)*BD.g l m y))) ∧
    (∀ (y : ℝ) (H r t u : ℂ), 0 < l → y^2=m^2 → r ≠ 0 → t ≠ 0 → u ≠ 0 → r+t+u = 1 →
      Evaluates (BD.diagramD α d l m y r t u) ((1-(d:ℂ))*BD.g l m y*Q (l+y) r t u) ∧
      Evaluates (fun ε => trispectrum α d l m y (BD.softSK l m y ε) H r t u ε)
        (softResult d (ix l) (Δ y) (BD.g l m y) (Q (l+y) r t u) H) ∧
      Evaluates (BD.squeezed α d l m y)
        ((1-(d:ℂ))*BD.g l m y*V d (ix l) (Δ y)*(Clock.sk (l+y)*J (l+y)))) ∧
    (0 < l → normSq (BD.g l m m / BD.g l m (-m)) = BD.ch (l-m)/BD.ch (l+m)) ∧
    (10 ≤ m → ‖BD.three (1/2) 40 m‖ < ‖BD.diagramA α m‖ ∧
      (m^2+9/4 = (24.8:ℝ)^2 → 0.037 < ‖BD.three (1/2) 40 m‖ / ‖BD.diagramA α m‖ ∧
        ‖BD.three (1/2) 40 m‖ / ‖BD.diagramA α m‖ < 0.038)) ∧
    (∀ (w y ρ : ℝ) (A B : ℂ), 0 < |y| → radius w y ρ < 1 →
      ‖omitted w y ρ A B‖ ≤ allowance w y ρ A B) ∧
    (∀ (z : ℂ) (θ : ℝ), (z*conj (cis θ)).re = ‖z‖ * Real.cos (θ-z.arg)) ∧
    (∀ P x : ℝ, 0 < x → HasDerivAt (phase l m P) ((l-P*x-ω m x)/x) x) ∧
    (m < l →
      Tendsto (fun n : ℝ => normSq (BD.g (n*l) (n*m) (n*m)/BD.g (n*l) (n*m) (-(n*m))) /
        decay (n*m)^2) atTop (𝓝 1) ∧
      (∀ r t u : ℂ, c ≠ 0 →
        Tendsto (fun n : ℝ => normSq (((c:ℂ)*BD.g (n*l) (n*m) (n*m)*Q (n*l+n*m) r t u) /
          ((c:ℂ)*BD.four (n*l) (n*m) r t u))/decay (n*m)^2) atTop (𝓝 (((l+m)/(l-m))^2))) ∧
      (∀ r t u : ℂ, Tendsto (fun n : ℝ => n^2*normSq (BD.four (n*l) (n*m) r t u)) atTop
        (𝓝 (Real.pi^2*l/(m*(l+m)^2)))) ∧
      Tendsto (fun n : ℝ => n^4*normSq (BD.three d (n*l) (n*m))) atTop
        (𝓝 ((1-d)^2*amplitude d l m^2*Real.pi^2*l/(16*m*(l^2-m^2)^2))) ∧
      (∀ P x y : ℝ, 0 < P → 0 < x → l = P*x+ω m x → l = y+ω m y →
        (y = (l^2-m^2)/(2*l) ∧ 0 ≤ (l-m)/P-x ∧ (l-m)/P-x ≤ (l-m)^2/(2*m*P^3)) ∧
        latePhase l m P ((l-m)/P) - phase l m 1 y = δ l m - (l-m)*Real.log P ∧
        (let err := δ l m - (l-m)*Real.log P - (phase l m P x - phase l m 1 y)
         0 ≤ err ∧ err ≤ (l-m)^2/(2*m*P^2))) ∧
      (∀ r t u : ℝ, r+t+u = 1 → 2*r ≤ 1 → 2*t ≤ 1 → 2*u ≤ 1 →
        softWeights d l m r t u = total d l m (shape l m r t u)) ∧
      (∀ r t u : ℝ, r+t+u = 1 → 2*r < 1 → 2*t < 1 → 2*u < 1 →
        0 < r → 0 < t → 0 < u →
        Tendsto (fun n : ℝ => n^2*normSq (Paper.graphSum α c l m r t u n))
          atTop (𝓝 (Real.pi^2*l/(m*(l+m)^2)*total d l m (shape l m r t u)^2))) ∧
      softWeights d l m (1/3) (1/3) (1/3) = (1-d)^2*eqBracket d l m ∧
      (∀ Λ k q : ℝ, 0 < Λ → 0 < k → 0 < q →
        |shape4 (l*Λ) (k^3*q) (3*k)
          (Real.pi*α^2/(4*Λ^4*k^6*q^3)*√(l/m)/(l+m)*softWeights d l m (1/3) (1/3) (1/3))| =
        16*Real.pi*(1-d)^2*l^2/(27*(l+m))*(α/Λ)^2*√(l/m)*|eqBracket d l m| ∧
        ∀ z : ℂ, shape3 (l*Λ) k q (α^2*(2*k)^3/(2*Λ^3*(k*k*q)^3)*‖z‖) =
          -2*fOsc l α Λ ‖z‖*(2*√2))) := by
  intro d
  exact ⟨fun _ _ hs hz => BD.integral_eq hs m hz, fun _ _ hs hz => BD.analytic hs m hz,
    fun y hl _ => ⟨BD.soft_eval l m y hl,BD.derivative_mixing α d l m y hα hl⟩,
    fun y H r t u hl hy => BD.projected α d l m y H r t u hα hl hy,
    fun hl => (BD.quotient l m hl hm).1,
    BD.comparison α m hα, omitted_bound,
    oscillation, fun P x => phaseDeriv l m P x hm, fun hl =>
    ⟨BD.suppression l m hm hl,fun r t u hc => BD.frequency_ratio c l m hc hm hl r t u,
      BD.four_limit l m hm hl,BD.three_limit d l m hm hl,
      fun P x y hp hx hard soft => ⟨saddles hm hl hp hx.le hard soft,
        phaseShift l m P y hm hl hp soft, phaseError l m P x y hm hl hp hx hard soft⟩,
      fun r t u => triangle d r t u hl hm,fun r t u hs a b e hr ht hu =>
        let R := Paper.physical_coefficients α c l m hα hm hl r t u hr ht hu hs a b e
        Paper.measured_total hα hm hl hs a b e R.2.2.1 R.2.1,
      equilateral d hl hm,
      fun Λ k q hΛ hk hq => ⟨softShape l m α Λ k q d hl hm hΛ hk hq,
        fun z => squeezedShape l α Λ k q ‖z‖ (hm.trans hl) hΛ hk hq⟩⟩⟩

#print axioms InIn.reduce
#print axioms InIn.mixed_reduction
#print axioms InIn.ordered_error
#print axioms InIn.tail_eq
#print axioms BD.light
#print axioms BD.valid
#print axioms BD.exchangeSK_eval
#print axioms Bulk.pair_integrals
#print axioms Bulk.reconstruct
#print axioms Bulk.triangle_integrals
#print axioms Paper.reductions
#print axioms Bulk.SK.response_integral
#print axioms Paper.measured_total
#print axioms Paper.pair_limits
#print axioms Paper.individual
#print axioms imaginary_phase
#print axioms BD.joint_complex
#print axioms BD.three_complex
#print axioms Paper.sum_complex
#print axioms Paper.collapsed_scan
#print axioms Paper.weighted_softAt
#print axioms Paper.FiniteMatch.collapsed
#print axioms Paper.FiniteMatch.single
#print axioms Paper.FiniteMatch.squeezed
#print axioms AppendixA.rates
#print axioms AppendixA.components
#print axioms AppendixA.tOsc_limit
#print axioms AppendixA.curvature
#print axioms Paper.collapsed_leading
#print axioms Paper.AppendixB.quadrature
#print axioms Paper.AppendixB.tOsc_limit
#print axioms Paper.AppendixB.curvature
#print axioms Paper.AppendixC.curvature
#print axioms AppendixA.finite
#print axioms Paper.FiniteMatch.collapsed_ordered
#print axioms Paper.FiniteMatch.collapsed_ordered_leading
#print axioms AppendixA.geometric
#print axioms AppendixA.leading
#print axioms Paper.AppendixB.finite
#print axioms Paper.AppendixB.leading
#print axioms Paper.AppendixB.plus_rapid
#print axioms Paper.AppendixC.finite
#print axioms Paper.AppendixC.rate
#print axioms Paper.AppendixC.leading
#print axioms Bulk.SK.triangleLine_bound
#print axioms Paper.shared_waveforms
#print axioms Paper.uniform_soft
#print axioms Paper.waveforms
#print axioms Paper.clocks
#print axioms Paper.vertex_ne_zero
#print axioms Paper.shared_dip
#print axioms Bulk.SK.PairFlux.window_shared
#print axioms Bulk.SK.PairFlux.same_limits
#print axioms Bulk.SK.CommonLate.raw_difference
#print axioms Bulk.SK.CommonLate.edge_zero
#print axioms Bulk.SK.CommonLate.read_common_M
#print axioms Bulk.SK.CommonLate.read_common_N
#print axioms collapsed_clock
#print axioms soft_clocks
end Clock
