module
public import Clock.Branches
public import Clock.Vertices
public import Clock.Leading

/-! Compose the cutoff limits with the reduced diagram sums. All momenta in the
hard polynomials are scaled by their sum. The residual mixed integral H and
the oscillatory soft coefficients g may have arbitrary phases. -/
open Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock

def finitePart (w : ℝ) (p : ℂ → ℂ) (a b : ℝ) :=
  (∫ x in a..b, moment (s w) x * p x) + (a:ℂ)^s w / s w

lemma poly (w : ℝ) (p : ℂ → ℂ) (A B : ℂ)
    (hp : ∀ x, p x = 1+x+A*x^2+B*x^3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    finitePart w p a b = cutoff w A B a b := by
  unfold finitePart cutoff
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ hx : x ∈ Icc a b).1)
  have hn := ofReal_ne_zero.mpr hx'.ne'
  simp only [hp,kernel,base,moment]
  rw [show s w+2-1 = (s w-1)+2 by ring, show s w+2+1-1 = (s w-1)+3 by ring,
    cpow_add _ _ hn,cpow_add _ _ hn,cpow_ofNat,cpow_ofNat]
  ring

def jCut (w a b : ℝ) := -finitePart w (fun x => (1+x/2)^2) a b
def qCut (w : ℝ) (r t u : ℂ) (a b : ℝ) :=
  2 * Complex.sinh ((Real.pi:ℂ)*w/2-I*Real.pi/4) *
    finitePart w (fun x => (1+r*x)*(1+t*x)*(1+u*x)) a b / (r*t*u)

variable {ι : Type} {f : Filter ι} [f.IsCountablyGenerated] {a b : ι → ℝ}

lemma jLimit (w : ℝ) (ha : Tendsto a f (𝓝[>] 0)) (hb : Tendsto b f atTop) :
    Tendsto (fun n => jCut w (a n) (b n)) f (𝓝 (J w)) := by
  apply (quadratic w ha hb).congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn h g
  rw [jCut,poly w _ (1/4) 0 (by intro; ring) hn ((le_of_lt h).trans g)]

lemma qLimit (w : ℝ) (r t u : ℂ) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hs : r+t+u = 1) (ha : Tendsto a f (𝓝[>] 0)) (hb : Tendsto b f atTop) :
    Tendsto (fun n => qCut w r t u (a n) (b n)) f (𝓝 (Q w r t u)) := by
  have e := (cubic w r t u hr ht hu ha hb).div_const (r*t*u)
  rw [mul_div_cancel_left₀ _ (by simp [hr,ht,hu])] at e
  apply e.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)), hb.eventually (eventually_ge_atTop 1)]
    with n hn h g
  rw [qCut,poly w _ (r*t+r*u+t*u) (r*t*u) (by intro x; linear_combination x*hs)
    hn ((le_of_lt h).trans g)]

def sk (w : ℝ) := -2*I*Complex.sinh ((Real.pi:ℂ)*w/2-I*Real.pi/4)
def bisGraphs (d t z h g K : ℂ) :=
  (1-d)*g*(1+C d t z h)*K+(1-d)*g*(M d t z+N d t z h)*K

def pair (m : ℝ) (X jm jp : ℂ) :=
  (2:ℂ)^(-2*ix m) * (Gamma (-ix m)/Gamma (ix m)) * jp * conj jm * X

/-- L=|log R| and X denotes the phase X_paper^(iμ). -/
def oriented (l m L : ℝ) (X vm vp jm jp : ℂ) :=
  2*(forward (E l m) (decay m) (normSq (vm*jm)) (normSq (vp*jp))
    ((l-m)*L) ((l+m)*L) (l*L) (vp*conj vm*pair m X jm jp)).re

def clockSum (l m L : ℝ) (X vm vp : ℂ) :=
  summed (E l m) (decay m) (normSq (vm*J (l-m))) (normSq (vp*J (l+m)))
    ((l-m)*L) ((l+m)*L) (l*L) (vp*conj vm*(cross l m*X))

lemma collapsedLimit (α d l m L : ℝ) (X : ℂ) (ha0 : α ≠ 0)
    (ha : Tendsto a f (𝓝[>] 0)) (hb : Tendsto b f atTop) :
    let v := fun y => vertex d (ix l) (Δ y) (conj (χ α l m)/α)
    Tendsto (fun n => oriented l m L X (v (-m)) (v m)
      (jCut (l-m) (a n) (b n)) (jCut (l+m) (a n) (b n))) f
      (𝓝 (clockSum l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m)))) := by
  intro v
  have hv (y : ℝ) (hy : y^2=m^2) : v y = V d (ix l) (Δ y) := by
    obtain ⟨hz,ht,hh,_⟩ := dictionary α l m y ha0 hy
    exact vertex_eq d hz ht hh
  rw [hv _ (neg_sq m), hv _ rfl]
  let F := fun p : ℂ × ℂ => oriented l m L X (V d (ix l) (Δ (-m))) (V d (ix l) (Δ m)) p.1 p.2
  have hc : Continuous F := by unfold F oriented forward pair; fun_prop
  have e := hc.continuousAt.tendsto.comp ((jLimit (l-m) ha hb).prodMk_nhds (jLimit (l+m) ha hb))
  simpa only [F,oriented,branches,pair,clockSum,cross,Function.comp_def] using e

lemma softLimit (α d l m y : ℝ) (g H r t u : ℂ) (ha0 : α ≠ 0) (hy : y^2=m^2)
    (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hs : r+t+u = 1)
    (ha : Tendsto a f (𝓝[>] 0)) (hb : Tendsto b f atTop) :
    let h := conj (χ α l m)/α
    let w := l+y
    Tendsto (fun n => softGraphs d (ix l) (Δ y) h g (qCut w r t u (a n) (b n)) H)
      f (𝓝 (softResult d (ix l) (Δ y) g (Q w r t u) H)) ∧
    Tendsto (fun n => bisGraphs d (ix l) (Δ y) h g (sk w*jCut w (a n) (b n)))
      f (𝓝 ((1-(d:ℂ))*g*V d (ix l) (Δ y)*(sk w*J w))) := by
  intro h w
  obtain ⟨hz,hn,hh,_⟩ := dictionary α l m y ha0 hy
  constructor
  · have hc : Continuous (fun q => softGraphs d (ix l) (Δ y) h g q H) := by
      unfold softGraphs
      fun_prop
    have e := hc.continuousAt.tendsto.comp (qLimit w r t u hr ht hu hs ha hb)
    rw [← soft_exact d g _ H hz hn hh]
    exact e
  · have hc : Continuous (bisGraphs d (ix l) (Δ y) h g) := by unfold bisGraphs; fun_prop
    rw [← squeezed d g _ hz hn hh]
    exact hc.continuousAt.tendsto.comp ((jLimit w ha hb).const_mul (sk w))

/-- Real signal after including the conjugate orientation, including zero amplitude. -/
lemma oscillation (z : ℂ) (θ : ℝ) :
    (z*conj (cis θ)).re = ‖z‖ * Real.cos (θ-z.arg) := by
  rw [Real.cos_sub,mul_add,mul_left_comm _ _ (Real.cos _),norm_mul_cos_arg,
      mul_left_comm ‖z‖ _ (Real.sin _),norm_mul_sin_arg]
  simp [cis]
  ring

/-- Joint scaling (λ,μ) ↦ (nλ,nμ) bridges A.22 and the leading vertex.
The phase has been factored out, so the limit also covers its zeros. -/
lemma vertexLimit (d l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => V d (ix (n*l)) (Δ (-(n*m)))) atTop
      (𝓝 (amplitude d l m : ℂ)) := by
  let z := fun x : ℝ => (3:ℂ)/2*x - ix m
  have hz : z 0 ≠ 0 := by
    intro h
    have := congrArg im h
    simp [z,ix,hm.ne'] at this
  have ht : z 0-ix l ≠ 0 := by
    intro h
    have := congrArg im h
    simp [z,ix] at this
    linarith
  have hc : ContinuousAt (fun x => V d (ix l) (z x)) 0 := by
    have cz : Continuous z := by unfold z; fun_prop
    unfold V
    fun_prop (disch := exact mul_ne_zero hz ht)
  have v0 : V d (ix l) (z 0) = ↑(amplitude d l m) := by
    have eq : z 0 * (z 0-ix l) = -(m:ℂ)*(m+l) := by
      simp only [z,ix,ofReal_zero]
      ring_nf
      rw [I_sq]
      ring
    unfold amplitude V
    rw [eq,phase_sq]
    push_cast
    rw [add_comm (m:ℂ) l, neg_mul, div_neg]
    ring
  rw [← v0]
  apply (hc.tendsto.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' := ofReal_ne_zero.mpr hn.ne'
  have e : Δ (-(n*m)) = n*z n⁻¹ := by
    simp only [Δ,z,ix,ofReal_neg,ofReal_mul,ofReal_inv]
    field_simp
    ring
  rw [Function.comp_apply,e,show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  unfold V
  rw [← mul_sub,mul_pow,show (↑n:ℂ)*z n⁻¹*(n*(z n⁻¹-ix l)) =
    (n:ℂ)^2*(z n⁻¹*(z n⁻¹-ix l)) by ring, ← mul_assoc, mul_comm _ ((n:ℂ)^2),
    mul_assoc ((n:ℂ)^2), mul_div_mul_left _ _ (pow_ne_zero 2 hn')]

/-- Coefficient of cos(w₋ log R) in A.23, in units of the prefactor
of (3.15), including 1/(1−exp(−2πμ)) from A.7. -/
def cosineCoeff (d l m : ℝ) :=
  8/Real.pi * (E l m*normSq (V d (ix l) (Δ (-m))*J (l-m))) / (1-decay m^2)

lemma largeMass (d l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => cosineCoeff d (n*l) (n*m)) atTop (𝓝 (amplitude d l m ^ 2)) ∧
    Tendsto (fun n : ℝ => envelope (n*l) (n*m) / decay (n*m)^2)
      atTop (𝓝 ((Real.pi/8)^2)) := by
  have top (x : ℝ) (hx : 0 < x) : Tendsto (fun n : ℝ => n*x) atTop atTop :=
    tendsto_id.atTop_mul_const hx
  have low := top (l-m) (sub_pos.mpr hl)
  constructor
  · have v := continuous_normSq.continuousAt.tendsto.comp (vertexLimit d l m hm hl)
    have e := ((((decay_zero.comp (top l (hm.trans hl))).pow 2).const_add 1).mul
      (scaled_limit.comp low)).mul v
    have h := (e.const_mul (8/Real.pi)).div
      (((decay_zero.comp (top m hm)).pow 2).const_sub 1) (by norm_num)
    rw [normSq_ofReal,show 8/Real.pi*((1+(0:ℝ)^2)*(Real.pi/8)*
        (amplitude d l m*amplitude d l m))/(1-0^2) = amplitude d l m^2 by
          field_simp [Real.pi_ne_zero]; ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [cosineCoeff, Pi.div_apply, Function.comp_apply, normSq_mul,mul_sub]
    rw [← (weights (n*l) (n*m) (mul_pos hn hm)).1]
    ring
  · have h := ((ratio_limit.comp low).mul (ratio_limit.comp
      (top (l+m) (by linarith)))).const_mul ((Real.pi/8)^2)
    rw [one_mul,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,mul_add,mul_sub]
    rw [(weights (n*l) (n*m) (mul_pos hn hm)).2.2]
    have : 0 < decay (n*m) := Real.exp_pos _
    field_simp
end Clock
