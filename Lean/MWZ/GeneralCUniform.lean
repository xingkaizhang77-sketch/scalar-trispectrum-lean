module
public import MWZ.GeneralUniform
public import MWZ.GeneralCActual
/-! Uniform squeezed comparison without selecting an azimuth, a common
hard modulus at positive q, or even a limiting hard modulus. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralC
open MWZ.Window MWZ.Spectrum MWZ.ExchangeGradient MWZ.ExchangeSqueezed MWZ.ExchangeArm

def part (p : Model) (i j s : ℝ → Vec) :=
  integrated p p.BG i j s (integratedU p p.BG i j s)

lemma point (p : Model) (i j s : ℝ → Vec) (q : ℝ) :
    part p i j s q = part p (fun _ => i q) (fun _ => j q) (fun _ => s q) q := by
  unfold part integrated readC partialC originalC ExchangeGradient.released partialT
    ExchangeGradient.original physicalT integratedU partU surfaceU mixRows Attach.extract
  rfl

def measured (p : Model) (i j s : Vec) (q : ℝ) :=
  sumC p p.BG (fun _ => i) (fun _ => j) (fun _ => s)
    (integratedU p p.BG (fun _ => i) (fun _ => j) (fun _ => s)) q

def Estimate (p : Model) (ε q : ℝ) (i j s : Vec) : Prop :=
  let I := part p (fun _ => i) (fun _ => j) (fun _ => s) q
  Tendsto I pos0 (𝓝 (limUnder pos0 I)) ∧
  ‖measured p i j s q - ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m
    (mag i) (mag j) q)‖ < ε

def Uniform (p : Model) := ∀ d D : ℝ, 0<d → ∀ ε : ℝ, 0<ε → ∀ᶠ q in pos0, ∀ i j s : Vec,
  (mag i+mag j)/2 ∈ Icc d D → i+j+s=0 → mag s=q → Estimate p ε q i j s

theorem uniform {D : Central.Data} {p : Model} {g : Action.Grad} {pot : Wave}
    (t : General.Inputs D p g pot) : Uniform p := by
  intro d H hd ε he
  have u : ∀ᶠ q in pos0, ∀ K, General.admissible d H q K →
      Estimate p ε q (K 0) (K 1) (-(K 0+K 1)) := by
    apply General.transfer_all hd
    intro R L X hR hL path
    let i := fun q => X q 0
    let j := fun q => X q 1
    let s := fun (q:ℝ) => if mag (i q+j q)=q then -(i q+j q) else Triad.ray q
    have actual : ∀ᶠ q in pos0, s q = -(i q+j q) := path.physical.mono fun _ a => ite_eq_left a.2
    have m : Moving R i j s := by
      refine ⟨?_,?_,path.arms.1⟩
      · intro q hq
        unfold s
        split
        · rwa [mag_flip]
        exact Triad.radial hq
      · filter_upwards [actual] with q a
        rw [a,add_neg_cancel]
    have a := t.built.squeezedRead _ i j s hR m
    have b := (a.1 p.m rfl).1
    filter_upwards [actual,b,Metric.tendsto_nhds.mp (varying hR m a) ε he] with q z c f
    change Tendsto (part p i j s q) pos0 (𝓝 (limUnder pos0 (part p i j s q))) at c
    rw [point p i j s q] at c
    change Estimate p ε q (i q) (j q) (-(i q+j q))
    rw [←z]
    refine ⟨c,?_⟩
    rw [dist_zero_right] at f
    have eq : sumC p p.BG i j s (integratedU p p.BG i j s) q = measured p (i q) (j q) (s q) q := by
      unfold measured sumC ExchangeGradient.oriented
      have y := point p i j s q
      unfold part at y
      rw [y]
    rw [eq] at f
    exact f
  filter_upwards [u] with q h i j s b c r
  rw [eq_neg_of_add_eq_zero_right c] at r ⊢
  apply h (Link.mom i j (-i) (-j))
  rw [mag_flip] at r
  change ((mag i+mag j)/2,(mag (-i)+mag (-j))/2) ∈ Icc d H ×ˢ Icc d H ∧
    i+j+(-i + -j)=0 ∧ mag (i+j)=q
  rw [mag_flip,mag_flip]
  exact ⟨⟨b,b⟩,by abel,r⟩

end MWZ.GeneralC
