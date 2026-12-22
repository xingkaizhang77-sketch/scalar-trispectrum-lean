module
public import MWZ.ExchangeChargedBound
/-! An algebra of early-time tests. Coefficients can move with the
hard momenta, so long as they converge to the coefficient on the
reference triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {a : Bool} {R S : ℝ → Wave} {N w : Wave} {z : ℂ}

def Fits (p : Model) (P : Bool → Wave) (a : Bool) (R : ℝ → Wave) :=
  Matched p P a (fromCurrent R)

lemma Fits.plus (r : Fits p P a R) (s : Fits p P a S) :
    Fits p P a (fun q t => R q t + S q t) := by
  apply Matched.congr (Matched.plus r s)
  intro q e t _
  unfold fromCurrent
  ring

lemma Fits.equal (r : Fits p P a R) (d : ∀ q t, t≤ -1 → R q t = S q t) :
    Fits p P a S :=
  Matched.congr r (fun q e t ht => by rw [fromCurrent,fromCurrent,d q t ht])

lemma Fits.scale (r : Fits p P a R) (h : Tendsto N pos0 (𝓝 (N 0))) :
    Fits p P a (fun q t => N q * R q t) := by
  have m {M : Weight} {U : ℝ → Wave} {L B : ℂ} {f : Wave} (d : Tendsto f pos0 (𝓝 B))
      (e : Far M U L) : Far (fun q j t => f q * M q j t) U (B*L) := by
    constructor
    · intro q b hq hb
      simp_rw [mul_assoc]
      exact (e.1 q b hq hb).const_mul _
    apply ((frozen d).mul e.2).congr
    filter_upwards with q
    filter_upwards with b
    simp only [ExchangeLate.tail,mul_assoc,integral_const_mul]
  have j {M : Weight} {v : Wave} {B : ℂ} {f : Wave} (d : Tendsto f pos0 (𝓝 B))
      (e : Controlled p P a M v) :
      Controlled p P a (fun q l t => f q * M q l t) (fun w => B*v w) := by
    refine ⟨by simpa only [mul_zero] using m d e.error,fun w => m d (e.coeff w),?_⟩
    intro q b hb
    simp_rw [mul_assoc]
    exact (e.bound q b hb).const_mul _
  obtain ⟨v,i,k⟩ := r
  apply Matched.congr (M:=fun q e t => N q * fromCurrent R q e t)
    ⟨_,j h i,j (f:=fun _ => N 0) tendsto_const_nhds k⟩
  intro q e t _
  unfold fromCurrent
  ring

lemma Fits.minus (r : Fits p P a R) (s : Fits p P a S) :
    Fits p P a (fun q t => R q t - S q t) := by
  apply (r.plus (s.scale (N:=fun _ => -1) tendsto_const_nhds)).equal
  intro q t _
  ring

structure Phase (w : Wave) : Prop where
  imag : ∀ q, (w q).re=0
  moves : Tendsto w pos0 (𝓝 (w 0))

lemma Phase.plus {u : Wave} (g : Phase w) (h : Phase u) : Phase (fun q => w q + u q) :=
  ⟨fun q => by simp [g.imag,h.imag],g.moves.add h.moves⟩

lemma Phase.unit (h : Phase w) (q t : ℝ) : ‖exp (w q*t)‖ = 1 := by
  rw [norm_exp];simp [h.imag]

lemma monomial (hp : Physical p P) (ha : p.α≠0) (a : Bool) (hw : Phase w)
    (hz : z.re = -2) (hk : w 0 ≠ 0) (n : ℕ) :
    Fits p P a (fun q => pw n z (w q)) := by
  apply Matched.congr (mono_matched (N:=fun _ => 1) hp ha a n
    (show (z+2).re=0 by simp [hz]) hw.imag hw.moves hk tendsto_const_nhds)
  intro q e t ht
  have h := ofReal_ne_zero.mpr (neg ht).ne
  have u : Bulk.power (z+2) t = Bulk.power z t * (t:ℂ)^2 := by
    rw [Bulk.power,Bulk.power,cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr (neg ht)).ne')]
    simp
  simp only [mono,pw,fromCurrent,damping,ExchangeAbel.freq,u,ofReal_neg,neg_mul_neg,pow_succ,add_mul,exp_add]
  field_simp
  ring

end MWZ.ExchangeCharged
