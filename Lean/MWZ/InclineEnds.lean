module
public import MWZ.InclineBoth
import all Clock.SoftRetarded
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! Separate the past and future errors exactly. Neither cutoff needs to approach its endpoint first. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

open MWZ.Window MWZ.Window.Split
variable (p : Model) {k : ℝ} (H : Vacuum k p.m) (q y : Bool)

variable {ι : Type} {f : Filter ι} {a b Θ : ι → ℝ}

lemma to_past (hk : 0 < k) : Tendsto (timeAt k) atTop atBot := by
  apply (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.atTop_mul_const
    (inv_pos.mpr hk))).congr'
  exact .of_forall fun t => by simp [timeAt,div_eq_mul_inv]

lemma to_future (hk : 0 < k) : Tendsto (timeAt k) atBot future := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using! (Real.tendsto_exp_atBot.neg.div_const k),
    .of_forall fun _ => time_lt hk _⟩

lemma endpoint (hk : 0 < k) (s : Bool) {u du : Wave} (hu : Free k (Δ p.m) u du)
    (ha : Tendsto a f atBot) (b : ι → ℝ) :
    Tendsto (fun i => ((∫ t in timeAt k (b i)..timeAt k (a i), density u (Split.source p k q y s) t) -
      bracket (Flux.field p q y k) u du (timeAt k (a i))) -
      Flux.coeffAt p k q s y u du (timeAt k (b i))) f (𝓝 0) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have hf := Split.regular p k q y s
  have hq := Flux.quad_source p q y k s
  have d := (coeff_limit (Flux.field p q y k) hm hu hf hq neg_one_lt_zero).comp
    ((to_future hk).comp ha)
  have e := d.sub_const (Flux.coeffAt p k q s y u du (-1))
  unfold Flux.coeffAt at *
  rw [sub_self] at e
  apply e.congr'
  exact .of_forall fun i => by
    simp only [Function.comp_apply]
    rw [SoftRetarded.coeff_split _ hu hf hm hq neg_one_lt_zero (time_lt hk (a i)),
      SoftRetarded.coeff_split _ hu hf hm hq (time_lt hk (b i)) (time_lt hk (a i))]
    ring

lemma error (s : Bool) (ha : Tendsto a f atBot) (hb : Tendsto b f atTop)
    (hΘ : ∀ᶠ i in f, Θ i ∈ angles) :
    Tendsto (fun i => main p H q y s (Θ i) (a i) (b i) -
      Flux.coeffAt p k q s y (if s then H.v else H.u) (if s then H.dv else H.du) (timeAt k (b i)))
      f (𝓝 0) := by
  have z (Q : Bool) : Tendsto (fun i => corner p k Q y (Θ i) (b i)) f (𝓝 0) := by
    simpa only [corner,mul_zero] using
      (past_arc (Flux.chem p Q) p.m (Action.mu_pos p.principal).ne' y hb hΘ).const_mul (normal p k Q y)
  have c : Tendsto (fun i => if s then I * conj (corner p k (!q) y (Θ i) (b i))
      else corner p k q y (Θ i) (b i)) f (𝓝 0) := by
    cases s
    · exact z q
    · simpa only [ite_true,star_zero,mul_zero] using! ((z (!q)).star.const_mul I)
  have u : Free k (Δ p.m) (if s then H.v else H.u) (if s then H.dv else H.du) := by
    cases s
    · exact H.free
    · exact H.negative
  have h := (endpoint p q y H.pos s u ha b).add c
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hΘ] with i hi
  rw [both p H q y s hi]
  ring
end MWZ.Incline
