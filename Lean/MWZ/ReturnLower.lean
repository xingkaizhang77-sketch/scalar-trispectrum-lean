module
public import MWZ.ReturnDecay
/-! Vanish the past surface even as the terminal surface tends to zero independently. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}

open MWZ.Window.Late
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} 
  (hp : Tendsto (fun i => (W i).a) l atBot)
  (ht : Tendsto (fun i => (W i).b) l future)
  (hθ : θ ∈ Ioc (0:ℝ) 1)

variable (p : Model) (a b u : Bool) (hj : 0<mag j)
include hp ht hθ hj

theorem lower (v : ℝ) :
    Tendsto (fun i => surface p a v j (Sector.ray (W i) θ) 0 0 (W i).a) l (𝓝 0) := by
  let z (i : ι) := pointA a (W i) θ
  have k := lamp_rate hp ht hθ a hj
  have X := phase_rate hp ht hθ a (-ix p.l)
  have F : Rate l W θ 0 (fun i => Switching.factor 0 v (z i)) := by
    simpa only [Switching.factor,ofReal_zero,zero_mul,exp_zero,one_mul,neg_one_mul,zero_add,z] using
      ((Rate.const (-1)).mul (phase_rate hp ht hθ a (Δ v-3)))
  obtain ⟨m,d⟩ := massive_rate hp ht hθ p a hj
  have r := total_rate hp ht hθ p a hj
  have l1 := (Rate.const (Δ v)).mul (m.mul r)
  rw [zero_add] at l1
  have e := F.mul (((Rate.const (2*I*p.Λ)).mul k).mul (l1.sub (d.mul r)))
  have g := F.mul (((Rate.const (p.BG*(Δ v+ix p.l))).mul X).mul (k.mul k))
  have f := (e.vanish hp ht hθ (by linarith)).add (g.vanish hp ht hθ (by linarith))
  rw [add_zero] at f
  apply f.congr
  intro i
  have h := start_wave p j a (W i) θ
  unfold Switching.surface Switching.boundary Fields.P
  change _ = Switching.factor 0 v (pointA a (W i) θ) *
    (2*I*p.Λ*LogPlane.lamp a j false (pointA a (W i) θ)*
      (Δ v*wave (Sector.ray (W i) θ) p j 0 a (pointA a (W i) θ) - deriv (wave (Sector.ray (W i) θ) p j 0 a) (pointA a (W i) θ)) +
    p.BG*(Δ v+ix p.l)*exp (-ix p.l*pointA a (W i) θ)*LogPlane.lamp a j false (pointA a (W i) θ)^2)
  rw [h.1,h.2]
  unfold z
  ring
end MWZ.Return
