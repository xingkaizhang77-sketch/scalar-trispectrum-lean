module
public import MWZ.BDOrderBCFourthPath
/-! Restore every placement and the external normalization before
comparing both frequency branches and the Appendix B waveform. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External MWZ.ExchangeCarrier MWZ.ExchangeSurface MWZ.ExchangeBox MWZ.ExchangeCharged
open MWZ.Attach (cycle)
open Clock.Bulk.SK
variable {p : Model} {q r t i : ℝ} {K : Mom} {X : ℝ → Mom}
  {s : ℝ → Vec} {D : Central.Data}
  {g : Action.Grad} {pot : Wave}

def currentValue (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) :=
  Attach.norm p * (evalBD (current p K q o true) + evalBD (current p K q o false))
def pairedValue (p : Model) (K : Mom) (q : ℝ) :=
  currentValue p K q (some true) + currentValue p K q (some false)
def neutralValue (p : Model) (K : Mom) (q r t i : ℝ) :=
  Triangle.norm r t i *
    (Attach.norm p * evalBD (neutralE p p.BG K q true) +
      Attach.norm p * evalBD (neutralE p p.BG K q false))
def sumBD (p : Model) (K : Mom) (r t i q : ℝ) :=
  let Y := cycle K
  let Z := cycle Y
  Triangle.norm r t i * evalBD (directD p p.BG Z q) +
  Triangle.norm r t i * (currentValue p K q none + currentValue p Y q none +
    currentValue p Z q none) +
  (neutralValue p K q r t i + neutralValue p Y q t i r + neutralValue p Z q i r t) +
  Triangle.norm r t i * (pairedValue p Y q + pairedValue p Z q + pairedValue p K q)

lemma current_value (b : AtPoint p p.BG (X q) q) (d : GeneralB.HardAt p p.BG (X q) q)
    (o : Option Bool) :
    Tendsto (fun e => Attach.norm p * ExchangeCharged.integral p X o q e)
      pos0 (𝓝 (currentValue p (X q) q o)) := by
  have v (a : Bool) : Tendsto (unexpanded p a (ExchangeCharged.physical p X o a) q) pos0
        (𝓝 (evalBD (current p (X q) q o a))) := by
    rw [(b.currents o a).equal]
    exact (d.charged o a).value
  simp only [ExchangeCharged.integral,Fintype.sum_bool]
  exact ((v true).add (v false)).const_mul _

lemma pair_value (b : AtPoint p p.BG (X q) q) (d : GeneralB.HardAt p p.BG (X q) q) :
    Tendsto (currentC p X q) pos0 (𝓝 (pairedValue p (X q) q)) :=
  (current_value b d (some true)).add (current_value b d (some false))

lemma neutral_value (b : AtPoint p p.BG (X q) q) (d : GeneralB.HardAt p p.BG (X q) q)
    (r t i : ℝ) : Tendsto (exterior p p.BG X r t i q) pos0
      (𝓝 (neutralValue p (X q) q r t i)) := by
  have v (a : Bool) : Tendsto (readE p p.BG X a q) pos0
        (𝓝 (evalBD (neutralE p p.BG (X q) q a))) := by
    rw [(b.other a).equal]
    exact (d.neutral a).value
  exact (((v true).const_mul (Attach.norm p)).add ((v false).const_mul (Attach.norm p))).const_mul _

lemma fourth_sum (b : Fourth p p.BG (X q) q) (d : GeneralB.EndsAt p (X q) q) (r t i : ℝ) :
    Tendsto (ExchangeSingle.integrated p p.BG X r t i q) pos0 (𝓝 (sumBD p (X q) r t i q)) := by
  let Y := cycle ∘ X
  let Z := cycle ∘ Y
  have v₁ := current_value (X:=X) b.first d.first none
  have v₂ := current_value (X:=Y) b.second d.second none
  have v₃ := current_value (X:=Z) b.third d.third none
  have g := ((v₁.add v₂).add v₃).const_mul (Triangle.norm r t i)
  have j := (((neutral_value (X:=X) b.first d.first r t i).add
    (neutral_value (X:=Y) b.second d.second t i r)).add
    (neutral_value (X:=Z) b.third d.third i r t))
  have w := (((pair_value (X:=Y) b.second d.second).add (pair_value (X:=Z) b.third d.third)).add
    (pair_value (X:=X) b.first d.first)).const_mul (Triangle.norm r t i)
  exact ((((b.direct.joint.const_mul (Triangle.norm r t i)).add g).add j).add w)

open MWZ.ExchangeSingle (total)
def valB (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  sumBD p (Z q) (D.x/total D) (D.y/total D) (D.z/total D) q
def readFourth (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * valB D p Z q).re

structure FourthResult (D : Central.Data) (p : Model) (Z : ℝ → Mom) : Prop where
  details : ∀ᶠ q in pos0, Fourth p p.BG (Z q) q
  retract : ∀ᶠ q in pos0, Tendsto (GeneralB.sum D p Z q) pos0 (𝓝 (valB D p Z q))
  tones : Tendsto (fun q => valB D p Z q - GeneralB.envelope D p q) pos0 (𝓝 0)
  full : Tendsto (fun q => readFourth D p Z q - ExchangeSingle.target D p q) pos0 (𝓝 0)

theorem fourth_result (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) : FourthResult D p (GeneralB.frame X s) := by
  have b := fourth_all v ha hl m
  have d := GeneralB.endpoints v ha hl m
  have h : ∀ᶠ q in pos0, Tendsto (GeneralB.sum D p (GeneralB.frame X s) q) pos0
      (𝓝 (valB D p (GeneralB.frame X s) q)) := by
    filter_upwards [b,d] with q l k using fourth_sum l k _ _ _
  have t := GeneralB.signal v m
  refine ⟨b,h,t.complex.congr' ?_,t.finite.congr' ?_⟩
  · filter_upwards [h] with q w
    rw [w.limUnder_eq]
  filter_upwards [h] with q w
  unfold GeneralB.sum at w
  rw [ExchangeSingle.observable,w.limUnder_eq]
  rfl
end MWZ.BDOrderBC
