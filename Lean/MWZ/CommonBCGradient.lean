module
public import MWZ.CommonBCStable
public import MWZ.ExchangeGradientWick
/-! Derivative direct exchange. Both external assignments share the same
upper observation surface as the soft mixing vertex. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.ExchangeSqueezed
variable {g : Action.Grad} {pot f u : Wave} {j l s : ℝ → Vec} {R q e : ℝ}

lemma grad_weight (p : Model) (a : Bool) (r y : ℝ) (d : ℂ) (he : 0<e) :
    Good (ExchangeGradient.hard p a r y d e) := by
  have hk : (ExchangeGradient.freqH a r y).re=0 := by
    cases a <;> simp [ExchangeGradient.freqH,ExchangeLate.grad,Dyson.branchSign]
  have m (n : ℕ) (hn : 2≤n) : Good (ExchangeGradient.test p n (ExchangeGradient.freqH a r y) e) :=
    ExchangeGradient.integrable p hn hk he
  unfold ExchangeGradient.hard
  exact ((((m 2 le_rfl).scale _).add ((m 3 (by decide)).scale _)).add
    ((m 4 (by decide)).scale _)).scale _

def commonG (p : Model) (j l s : ℝ → Vec) (a : Bool) (q e b x : ℝ) :=
  ExchangeGradient.moving p a j l q e x * centeredAt p (s q) a b x

theorem gradient (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (c : Moving R j l s) (hq : 0<q) (hj : 0<mag (j q)) (hl : 0<mag (l q)) (a : Bool)
    (he : 0<e) :
    Stable (commonG p j l s a q e) (ExchangeGradient.original p (f 0) j l s a q e) := by
  have m : Good (ExchangeGradient.moving p a j l q e) := grad_weight p a _ _ _ he
  have hs : 0<mag (s q) := hq.trans_eq (c.radial q hq).symm
  apply (m.soft hp ha hs a).congr (fun _ _ _ _ => rfl)
  intro x hx
  rw [ExchangeGradient.original_eq h hp ha c hq hx hj hl a,c.radial q hq]
end MWZ.CommonBC
