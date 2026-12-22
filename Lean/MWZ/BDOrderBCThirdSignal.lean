module
public import MWZ.BDOrderBCThird
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External MWZ.ExchangeSqueezed MWZ.ExchangeArm MWZ.ExchangeGradient MWZ.ExchangeAbel
variable {p : Model} {P : Bool → Wave} {q R : ℝ} {i j s : ℝ → Vec}
  {g : Action.Grad} {pot f u : Wave}

lemma Compared.joint {X Y : Orders.Field} {v : ℂ} (t : Compared X Y v) :
    Tendsto (fun e => limUnder Tilt.ends (X e)) pos0 (𝓝 (evalBD Y)) := by
  obtain ⟨A,b,d⟩ := t.real.joint
  rw [t.equal]
  apply b.congr'
  filter_upwards [d] with e he using he.limUnder_eq.symm

def valC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) :=
  evalBD (directC p B i j s q) + evalBD (slopeC p B i j s q) +
    (evalBD (mixC p B i j s q false) + evalBD (mixC p B i j s q true) +
      (evalBD (mixC p B j i s q false) + evalBD (mixC p B j i s q true)))
def readThird (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := (q:ℂ)^ix p.l * (amplitude p * valC p B i j s q)
  V + conj V

structure ThirdResult (p : Model) (B : ℂ) (i j s : ℝ → Vec) (R : ℝ) : Prop where
  details : ∀ᶠ q in pos0, Third p B i j s q
  retract : ∀ᶠ q in pos0, Tendsto (integrated p B i j s (integratedU p B i j s) q)
    pos0 (𝓝 (valC p B i j s q))
  tones : ∀ v : ℝ, v^2=p.m^2 →
    Tendsto (Triad.sample v (valC p B i j s)) pos0 (𝓝 (ExchangeGradient.total p R v))
  full : Tendsto (fun q => readThird p B i j s q -
    ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m R R q)) pos0 (𝓝 0)

theorem third_result (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (hR : 0<R) (c : Moving R i j s) :
    ThirdResult p (f 0) i j s R := by
  have j₀ := third_all h hp ha c hR
  have x := combined h hp ha hR c
  have a {i j : ℝ → Vec} (k : Moving R i j s) (b : Bool) :
      ∀ᶠ q in pos0, Tendsto (partU p (f 0) i j s b q) pos0
        (𝓝 (evalBD (mixC p (f 0) i j s q b))) := by
    obtain ⟨_,_,r⟩ := partU_verified h hp ha hR k (v:=p.m) rfl b
    filter_upwards [r.1,third_all h hp ha k hR] with q t d
    rw [(d.first b).equal]
    exact t
  have b : ∀ᶠ q in pos0, Tendsto
      (integrated p (f 0) i j s (integratedU p (f 0) i j s) q)
        pos0 (𝓝 (valC p (f 0) i j s q)) := by
    filter_upwards [j₀,a c false,a c true,a c.swap false,a c.swap true] with q l d e w y
    exact (l.direct.joint.add l.gradient.joint).add ((d.add e).add (w.add y))
  refine ⟨j₀,b,fun v hv => ?_,?_⟩
  · apply (x.1 v hv).2.congr'
    filter_upwards [b,(shrink (show 0<Triad.dilation v from Real.exp_pos _)).eventually b]
      with q l n
    simp only [Triad.sample,l.limUnder_eq,n.limUnder_eq]
  · apply x.2.congr'
    filter_upwards [b] with q l
    rw [sumC,ExchangeGradient.oriented,l.limUnder_eq]
    rfl
end MWZ.BDOrderBC
