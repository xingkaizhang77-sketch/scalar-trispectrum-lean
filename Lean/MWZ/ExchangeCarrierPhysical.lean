module
public import MWZ.ExchangeCarrierMode

/-! Physical-order readout with a moving pair of hard legs. Only their
limiting magnitudes enter the resulting coefficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (power_scaled)

variable {p : Model} {P : Bool → Wave} {r y : ℝ → ℝ} {N : Wave}

lemma show_mono (n : ℕ) (z : ℂ) (K N : Wave) (q e : ℝ) {t : ℝ} (ht : t<0) :
    mono (n+2) z K N q e t =
    InIn.damping e (-t) * (N q * exp (K q*t) * Bulk.power z t * (t:ℂ)^n)/(t:ℂ)^2 := by
  have h := ofReal_ne_zero.mpr ht.ne
  rw [mono,pw,pw,ExchangeAbel.freq,add_mul,exp_add,InIn.damping,ofReal_neg]
  simp only [neg_mul,mul_neg,neg_neg,pow_add]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem scaled (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool) (h : Scales y N)
    (dr : Tendsto r pos0 (𝓝 (r 0))) (hr : 0<r 0) :
    Result p P a (fun q => leg P a (r q) (y q) (N q)) (leg P a (r 0) (y 0) (N 0)) := by
  apply apply_matched hp ha _ (leg_final h dr hp a)
  obtain ⟨A,B,C,D,u,b⟩ := mode_remainder hp ha a
  let K : Wave := fun q => speed a * ↑(r q + y q)
  have t : ∀ q, (K q).re = 0 := by intro q; cases a <;> simp [K,speed,Dyson.branchSign]
  have k : Tendsto K pos0 (𝓝 (K 0)) :=
    (continuous_ofReal.continuousAt.tendsto.comp (dr.add h.limits.1)).const_mul _
  have g : K 0 ≠ 0 := mul_ne_zero
    (by cases a <;> simp [speed,Dyson.branchSign]) (ofReal_ne_zero.mpr (add_pos hr (h.pos 0)).ne')
  have z : (ix p.l).re=0 := by simp [ix]
  have j : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp h.limits.1
  have m : Tendsto (fun q => (y q:ℂ)^ix p.l) pos0 (𝓝 ((y 0:ℂ)^ix p.l)) :=
    ((hasDerivAt_id' (y 0:ℂ)).cpow_const (c := ix p.l) (ofReal_mem_slitPlane.mpr (h.pos 0))).continuousAt.tendsto.comp j
  let E : Wave := fun q => N q * A * y q
  let F : Wave := fun q => N q * B
  let G : Wave := fun q => N q * (y q:ℂ)^ix p.l * C * y q
  let J : Wave := fun q => N q * (y q:ℂ)^ix p.l * D
  have e₁ := mono_matched hp ha a (1+2) (z:=0) rfl t k g (N:=E) ((h.limits.2.mul_const A).mul j)
  have e₂ := mono_matched hp ha a (0+2) (z:=0) rfl t k g (N:=F) (h.limits.2.mul_const B)
  have e₃ := mono_matched hp ha a (1+2) z t k g (N:=G) (((h.limits.2.mul m).mul_const C).mul j)
  have e₄ := mono_matched hp ha a (0+2) z t k g (N:=J) ((h.limits.2.mul m).mul_const D)
  apply (((e₁.plus e₂).plus (e₃.plus e₄)).plus (scaled_residue h dr hp a u b)).congr
  intro q e x hx
  have h₁ := ExchangeAbel.neg hx
  rw [show_mono _ _ _ _ _ _ h₁,show_mono _ _ _ _ _ _ h₁,
    show_mono _ _ _ _ _ _ h₁,show_mono _ _ _ _ _ _ h₁]
  have f : exp (K q*x) = exp (speed a*r q*x)*exp (speed a*↑(y q*x)) := by
    unfold K
    rw [← exp_add,ofReal_add,ofReal_mul]
    congr 1
    ring
  rw [fromCurrent,rem,f,power_scaled (h.pos q) h₁]
  simp only [leg,← show speed a = -I * Dyson.branchSign a from rfl,E,F,G,J,pow_one,pow_zero,
    ofReal_mul,show Bulk.power 0 x=1 by simp [Bulk.power]]
  ring

open scoped Classical

def safe (s : Set ℝ) {α : Type} (x : ℝ → α) (v : α) (q : ℝ) :=
  if q ∈ s ∧ q≠0 then x q else v

lemma safe_zero (s : Set ℝ) {α : Type} (x : ℝ → α) (v : α) : safe s x v 0 = v := by
  simp [safe]

lemma safe_limit {s : Set ℝ} (hs : s ∈ pos0) {α : Type} [TopologicalSpace α]
    {x : ℝ → α} {v : α} (h : Tendsto x pos0 (𝓝 v)) :
    Tendsto (safe s x v) pos0 (𝓝 (safe s x v 0)) := by
  rw [safe_zero]
  apply h.congr'
  filter_upwards [hs,self_mem_nhdsWithin] with q hq n
  simp [safe,hq,(mem_Ioi.mp n).ne']

theorem actual (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool)
    {R : ℝ} {c : ℂ} (hr : 0<R) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 R))
    (dn : Tendsto N pos0 (𝓝 c)) :
    Result p P a (fun q => leg P a (r q) (y q) (N q)) (leg P a R R c) := by
  let B := R + ‖c‖ + 1
  have g : R < B := by unfold B; linarith [norm_nonneg c]
  have j : ‖c‖ < B := by unfold B; linarith
  let s := {q : ℝ | y q ∈ Icc (R/2) B ∧ ‖N q‖≤B}
  have hs : s ∈ pos0 :=
    (dy.eventually (Icc_mem_nhds (half_lt_self hr) g)).and (dn.norm.eventually (ge_mem_nhds j))
  have u : Scales (safe s y R) (safe s N c) := by
    refine ⟨⟨safe_limit hs dy,safe_limit hs dn⟩,R/2,B,half_pos hr,?_⟩
    intro q
    unfold safe
    split
    · rename_i l
      exact ⟨l.1.1.1,l.1.1.2,l.1.2⟩
    exact ⟨(half_lt_self hr).le,g.le,j.le⟩
  have b := scaled hp ha a u (safe_limit hs dr) (by rwa [safe_zero])
  simp only [safe_zero] at b
  apply b.congr
  filter_upwards [hs,self_mem_nhdsWithin] with q l m
  simp [safe,l,(mem_Ioi.mp m).ne']
end MWZ.ExchangeCarrier
