module
public import MWZ.CommonBCStable
/-! Both mixed lines end at the same time b. Their two defects and their
product are controlled before the limit is taken in the outer integral. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x e : ℝ}
  {i j : Vec} {U : Wave}

lemma Regular.raw (hp : Physical p P) (ha : p.α ≠ 0) (hj : 0<mag j) (a : Bool) :
    Regular a (rawLimit p j a) := by
  obtain ⟨B,_,h⟩ := ExchangeCarrier.local_bound hp (!a) hj
  refine ⟨⟨0,BDOrderBC.hard_admits hp ha hj a⟩,
    ‖pref p * SoftRetarded.dilation (mag j) p.l‖ * B, fun t ht => ?_⟩
  rw [(line_limit hp hj a ht.2).2, norm_conj, rescale, ← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left (h (mag j*t) (mul_neg_of_pos_of_neg hj ht.2)
    (by rw [←mul_neg]; exact mul_le_of_le_one_right hj.le (by linarith [ht.1])))
    (norm_nonneg _)

lemma Regular.flip (h : Regular (!a) U) : Regular a (fun x => conj (U x)) := by
  obtain ⟨_,l⟩ := h.lift
  obtain ⟨B,b⟩ := h.localBound
  exact ⟨⟨_,l.flip⟩,B,fun x hx => (norm_conj _).le.trans (b x hx)⟩

lemma regular_pow (a : Bool) (n : ℕ) : Regular a (fun x => (x:ℂ)^n) := by
  refine ⟨⟨0,BDOrderBC.clock_power a n⟩,1,fun x hx => ?_⟩
  rw [norm_pow,norm_real,Real.norm_of_nonpos hx.2.le]
  exact pow_le_one₀ (neg_nonneg.mpr hx.2.le) (by linarith [hx.1])

def finiteBody (p : Model) (i j : Vec) (a : Bool) (W : Wave) (e b x : ℝ) :=
  damping e (-x) * W x * reversedAt p j a b x * centeredAt p i a b x / (x:ℂ)^4
def completeBody (p : Model) (i j : Vec) (a : Bool) (W : Wave) (e x : ℝ) :=
  damping e (-x) * W x * rawLimit p j a x * Triad.centered p a x (mag i) / (x:ℂ)^4

lemma Regular.mixed (h : Regular a U) (hp : Physical p P) (ha : p.α≠0)
    (hi : 0<mag i) (hj : 0<mag j) (he : 0<e) {W : Wave}
    (w : ∀ x<0, W x = U x * (x:ℂ)^2) :
    Stable (finiteBody p i j a W e) (completeBody p i j a W e) := by
  have g := ((h.mul (Regular.raw hp ha hj a)).good he).soft hp ha hi a
  have v := ((h.mul (((regular_mode p (!a) hj).scale (pref p)).flip)).good he).soft hp ha hi a
  have m : Tendsto (fun b => conj (tail p (mag j) (!a) b)) future (𝓝 0) := by
    simpa only [map_zero] using! (show Tendsto (fun b => conj (tail p (mag j) (!a) b))
      future (𝓝 (conj (0:ℂ))) from
      continuous_star.continuousAt.tendsto.comp (basic_zero p hj (!a)))
  apply (g.drop_sub m v).congr
  · intro b hb x hx
    have j := ofReal_ne_zero.mpr (hx.trans_lt hb).ne
    rw [finiteBody,reversed_eq hp hj a hx hb,miss,outer,outer,w _ (hx.trans_lt hb)]
    simp only [map_mul]
    field_simp
  intro x hx
  have j := ofReal_ne_zero.mpr hx.ne
  rw [completeBody,outer,w _ hx]
  field_simp
end MWZ.CommonBC
