module
public import MWZ.TraceDirect
/-! At the closing surface the leading power from each type of mixing
matches the one obtained by integrating its reduced source. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) (k : ℝ) (q y : Bool) {v : ℝ}

lemma denominator (l : ℝ) (hv : v^2=p.m^2) :
    -(Δ v - ix l)*Clock.s (l+v) = (p.m:ℂ)^2+9/4-l^2+3*ix (-l) := by
  have u : (v:ℂ)^2=(p.m:ℂ)^2 := by exact_mod_cast hv
  unfold Δ Clock.s ix
  push_cast
  linear_combination u + ((l:ℂ)^2-v^2)*I_sq

lemma amount_eq (hv : v^2=p.m^2) :
    Flux.amount p k q y v =
      coefficient p q y v * (extNorm k^2 / Clock.s (Split.freq p q+v)) := by
  let l := Split.freq p q
  have h := s_ne (l+v)
  cases y
  · have hn : (p.m:ℂ)^2+9/4-l^2+3*ix (-l) ≠ 0 := by simpa using bg_ne (-l) p.m
    simp only [Flux.amount,Flux.base,coefficient,SoftRetarded.weight,Bool.false_eq_true,
        ite_false,add_zero,← show l = Split.freq p q from rfl]
    rw [← denominator p l hv] at hn ⊢
    have t := neg_ne_zero.mp (left_ne_zero_of_mul hn)
    field_simp
  · have e : move (Δ v) (ix l) 1 = Clock.s (l+v) := by
      unfold move Δ Clock.s ix
      push_cast
      ring
    simp only [Flux.amount,Flux.base,coefficient,SoftRetarded.weight,ite_true,zero_mul,zero_div,
      mul_zero,zero_add,← show l = Split.freq p q from rfl,e]
    field_simp

lemma lead_eq (hv : v^2=p.m^2) (t : ℝ) :
    Flux.leading p k q t true v =
      I * plainCoef p * endPower (Split.freq p q) v (extNorm k^2) t := by
  simp only [Flux.leading,Flux.lead,amount_eq p k q _ hv,Split.endpoint,
    pinch,Moving.phase,MWZ.sign,ite_true,endPower]
  ring

lemma no_heavy (u : Bool) {t : ℝ} (ht : t < 0) :
    let v := index p.m u
    Order.basis p u t * (I * plainCoef p * endPower (Split.freq p q) v (extNorm k^2) t) =
    ((-deltaWeight p.m 1 u u)*I*plainCoef p*(extNorm k^2 / Clock.s (Split.freq p q+v))) *
      Bulk.power (ix (Split.freq p q)) t := by
  have e (l v : ℝ) : Bulk.power (Δ (-v)) t * Flux.oscill l v t = Bulk.power (ix l) t := by
    rw [Bulk.power,Flux.oscill,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
    congr 1
    unfold Δ Clock.s ix
    push_cast
    ring
  dsimp only [Order.basis,endPower]
  rw [← e (Split.freq p q) (index p.m u)]
  ring
end MWZ.Trace
