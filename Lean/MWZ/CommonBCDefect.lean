module
public import MWZ.CommonBCRows
public import MWZ.CommonTransport
/-! Separable defects of a hard current. The decreasing outer
exponential is retained when either leaf is replaced by a tail. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.CommonTransport (Vanish Kernel)
open MWZ.BDOrderBC (Admits)
variable {G H : Kernel} {U V : ℝ → Wave} {A W : Wave} {r m : ℝ} {j : Vec}

structure Lost (G : Kernel) (U : ℝ → Wave) : Prop where
  change : Vanish (fun e b x => U e x - G e b x)
  small : ∀ {A : Wave}, Tendsto A future (𝓝 0) → Vanish (fun e b x => A b * U e x)

lemma Lost.scaled (u : Lost G U) (z : Tendsto A future (𝓝 0)) :
    Vanish (fun e b x => A b * G e b x) := by
  apply ((u.small z).sub (u.change.scale z)).congr
  intros
  ring

lemma Lost.reduce (u : Lost G U) (z : Tendsto A future (𝓝 0)) (v : Lost H V) :
    Lost (fun e b x => G e b x - A b * H e b x) U := by
  refine ⟨(u.change.add (v.scaled z)).congr ?_,u.small⟩
  intros
  ring

lemma Lost.congr (u : Lost G U) (d : ∀ e : ℝ, 0<e → ∀ b : ℝ, b<0 → ∀ x≤b, G e b x=H e b x)
    (c : ∀ e x, x<0 → U e x=V e x) : Lost H V := by
  refine ⟨u.change.congr ?_,fun {_} z => (u.small z).congr ?_⟩
  · intro e he b hb x hx
    rw [c e x (hx.trans_lt hb),d e he b hb x hx]
  intro e _ b hb x hx
  rw [c e x (hx.trans_lt hb)]

lemma damp_vanish (z : Tendsto A future (𝓝 0)) (h : Admits a r W) (n : r<0)
    {B : Wave} (j : Admits a 0 B)
    (ig : ∀ e : ℝ, 0<e → IntegrableOn (fun x => outer W e x * B x) (Iio 0)) :
    Vanish (fun e b x => A b * (outer W e x * B x)) := by
  refine (Vanish.atom z ((h.div_time 2).rmul j) n ?_).congr ?_
  · intro e he
    apply (ig e he).congr
    filter_upwards with x
    rw [outer];ring
  intros
  rw [outer];ring

lemma basic_lost (h : Admits a r W) (n : r<0) (w : Regular a W)
    (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) :
    Lost (fun e b x => outer W e x * centeredAt p j a b x)
      (fun e x => outer W e x * Triad.centered p a x (mag j)) := by
  have v := (basic_zero p hj a).div_const (softScale p (mag j))
  rw [zero_div] at v
  have y : Admits a 0 (rightMode p a (mag j)) := ⟨_,BDOrderBC.small_mode p a hj⟩
  refine ⟨(damp_vanish v h n y (fun e he => (w.good he).contour p a hj)).congr ?_,
    fun {_} z => damp_vanish z h n (BDOrderBC.centered hp ha hj a)
      (fun e he => ((w.good he).soft hp ha hj a).full)⟩
  intro _ _ b hb x hx
  rw [centered_eq hp ha hj a hx hb,correction,miss]
  ring

variable {F : Bool → Wave}

theorem Solved.lost (v : Solved p k a F) (hk : 0<k)
    (h : Admits a r W) (w : Regular a W) (l : Admits a m (hard p k a F))
    (n : r+m<0) (d : r<0) (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) :
    Lost (fun e b x => outer (fun t => W t * limited p k a b F t) e x * centeredAt p j a b x)
      (fun e x => outer (fun t => W t * hard p k a F t) e x * Triad.centered p a x (mag j)) := by
  have r := basic_lost (h.mul l) n (w.mul v.regular) hp ha hj
  have q : Admits a 0 (rightMode p a k) := ⟨_,BDOrderBC.small_mode p a hk⟩
  have u := basic_lost (h.rmul q) d (w.mul (regular_mode p a hk)) hp ha hj
  apply (r.reduce (ExchangePinch.span_zero (v.gap (-1) neg_one_lt_zero)) u).congr
    _ (fun _ _ _ => rfl)
  intro _ _ b hb x hx
  simp only [outer,limited,(v.reading hx hb).limUnder_eq]
  ring

end MWZ.CommonBC
