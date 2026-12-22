module
public import MWZ.CommonRay
import all MWZ.CommonBCMixed
public import MWZ.CommonBCLayout
/-! Tilted rays for E, U and the gradient pair while both mixing
lines retain the moving common final time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.BDOrderBC
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.ExchangeBox
variable {r R q : ℝ} {U W : Wave} {j : Vec}
  {K : Mom} {g : Action.Grad} {pot f u : Wave} {i₁ i₂ s : ℝ → Vec}
lemma rayMixed (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (l : Admits a r U) (hr : r<0) (w : ∀ x<0, W x = U x * (x:ℂ)^2) :
    Has a (finiteBody p i j a W) := by
  have h := BDOrderBC.hard_admits hp ha hj a
  have l' : Admits a 0 (fun x => conj (pref p * rightMode p (!a) (mag j) x)) :=
    (Admits.scale (show Admits (!a) 0 (rightMode p (!a) (mag j)) from
      ⟨_,small_mode p (!a) hj⟩) (pref p)).flip
  have s₀ : Admits a 0 (rightMode p a (mag i)) := ⟨_,small_mode p a hi⟩
  have s₁ := BDOrderBC.centered hp ha hi a
  have T {V : Wave} (v : Admits a 0 V) :=
    (Has.atom (((l.rmul v).rmul s₁).div_time 2) hr).sub
      ((Has.atom (((l.rmul v).rmul s₀).div_time 2) hr).scale
        (fun b => CommonBC.tail p (mag i) a b / softScale p (mag i)))
  apply ((T h).sub ((T l').scale (fun b => conj (CommonBC.tail p (mag j) (!a) b)))).congr
  intro e _ b hb x hx
  rw [finiteBody,reversed_eq hp hj a hx hb,centered_eq hp ha hi a hx hb,CommonBC.correction,
    miss,miss,w _ (hx.trans_lt hb)]
  simp only [map_mul]
  field_simp [ofReal_ne_zero.mpr (hx.trans_lt hb).ne]

theorem rayE (_h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (l : BDOrderBC.OpenLegs K q) (hq : 0<q) (a : Bool) :
    Has a (commonE p K a q) := by
  have hv' (n) : Admits a (-(mag (K 0)+mag (K 1))) (termE p K a n) :=
    ((exponential a (add_pos l.l l.m)).scale _).rmul (clock_power a n)
  have t' : Admits a (-(mag (K 0)+mag (K 1))) (kernelE p K a) :=
    ((hv' 0).add (hv' 1)).add (hv' 2)
  have d : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  exact rayMixed hp ha d l.r t' (neg_lt_zero.mpr (add_pos l.l l.m)) (pair_eq p l.l l.m a)

theorem rayU (_h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (c : ExchangeSqueezed.Moving R i₁ i₂ s) (hq : 0<q)
    (hi : 0<mag (i₁ q)) (hj : 0<mag (i₂ q)) (a : Bool) :
    Has a (commonU p i₁ i₂ s a q) := by
  have d : 0<mag (s q) := by rwa [c.radial q hq]
  exact rayMixed hp ha d hj ((exponential a hi).scale (unitU p (mag (i₁ q)) a)) (neg_lt_zero.mpr hi)
    (current_eq p hi a)

open ExchangeGradient in
theorem rayG (_h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (c : ExchangeSqueezed.Moving R i₁ i₂ s) (hq : 0<q)
    (hi : 0<mag (i₁ q)) (hj : 0<mag (i₂ q)) (a : Bool) :
    Has a (commonG p i₁ i₂ s a q) := by
  have hs : 0<mag (s q) := hq.trans_eq (c.radial q hq).symm
  have l : Admits a 0 (rightMode p a (mag (s q))) := ⟨_,small_mode p a hs⟩
  have t : Admits a (-mag (i₁ q)+ -mag (i₂ q)) (ExchangeGradient.moving p a i₁ i₂ q 0) := by
    apply ((((clock a (ix p.l)).scale (MWZ.sign a * coupling p)).lmul
      (across hi hj a (scalar (i₁ q) (i₂ q)))).div_time 4).congr
    intro x hx
    rw [ExchangeGradient.moving,ExchangeGradient.hard_eq,Orders.damp_zero,ExchangeGradient.poly]
    ring
  have v := (Has.atom (t.rmul l) (by linarith)).scale
    (fun b => CommonBC.tail p (mag (s q)) a b / softScale p (mag (s q)))
  have y := Has.atom (t.rmul (BDOrderBC.centered hp ha hs a)) (by linarith)
  apply (y.sub v).congr
  intro e _ b hb x hx
  rw [commonG,centered_eq hp ha hs a hx hb,CommonBC.correction,miss,ExchangeGradient.moving,
    ExchangeGradient.hard_eq,ExchangeGradient.hard_eq,Orders.damp_zero]
  ring
end MWZ.CommonRay
