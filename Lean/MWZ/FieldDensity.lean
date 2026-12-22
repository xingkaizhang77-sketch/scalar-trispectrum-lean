module
public import MWZ.ArmObserved
public import MWZ.OrigActionEnd
/-! Compare the original and rotated tree currents for a hard pair.
K is the external leg, r = ηK', W=(kη)^2, S=(-η)^z, X=(-η)^(-iλ).
G is the rotated mixed leg, D=ηG'. The original sigma carries X⁻¹.
A common factor S/Λ² is kept outside the two currents. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

def drive (X K r : ℂ) :=
  X * (I*p.α*K + 2*(1-p.c)*p.l*p.BG*r)/(p.Λ:ℂ)
def shift (X K G : ℂ) := (p.Λ:ℂ)*G-I*p.BG*X*K
def slope (X K r D : ℂ) := (p.Λ:ℂ)*D-I*p.BG*X*(r-ix p.l*K)
def pair (W K r : ℂ) := W*K^2-r^2
def rot (W X K r G : ℂ) :=
  X*(-(p.α:ℂ)*K^2+2*(1-p.c)*p.BG*pair W K r) +
    4*(1-p.c)*p.l*p.Λ*r*G
def orig (z W X K r Y T : ℂ) :=
  -2*p.c*p.BG*X*pair W K r +
    2*((I*z+2*(1-p.c)*p.l)*r*Y-I*r*T+I*W*K*Y)
def diff (z W X K r G D : ℂ) :=
  orig p z W X K r (shift p X K G) (slope p X K r D) - rot p W X K r G

lemma alpha_eq (z : ℂ) (hz : z*(3-z) = (p.m:ℂ)^2+9/4) :
    p.BG * (z*(3-z)-(p.l:ℂ)^2+3*ix p.l) = p.α := by
  rw [hz,Model.BG,χ]
  exact div_mul_cancel₀ _ (bg_ne _ _)

theorem rotated_action (W X K r G S : ℂ) :
    2*(p.Λ:ℂ)^2 *
      (Action.cubic p.c p.α p.Λ p.l 0 X p.BG (conj p.BG) K (-r) (pair W K r) 0 S +
       Action.cubic p.c p.α p.Λ p.l 0 0 p.BG (conj p.BG) 0 (-r) 0 G S) =
    S * rot p W X K r G := by
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  unfold Action.cubic rot
  field_simp
  ring

def leg (K d : ℂ) : Original.Mode := ⟨fun _ => K, fun _ => d⟩
/-- Use the actual derivative slots in the unredefined action, before any
integration by parts at the current. This orientation has a soft dagger. -/
theorem original_action (j : Vec) (x : ℝ) (z X T K r G D S : ℂ) (hx : T*X=1) :
    let J := leg K (-r)
    let Y := leg (T*G/p.Λ) (T*(-ix p.l*G-D)/p.Λ)
    let Z := leg (X*S) ((ix p.l-z)*X*S)
    (p.Λ:ℂ)^2 * (Original.directAt p true j (-j) 0 J J Z x +
          2 * Original.currentAt p j (-j) 0 J Y Z x) =
    S * orig p z ((mag j:ℂ)^2*(x:ℂ)^2) X K r G D := by
  intro J Y Z
  have h := ofReal_ne_zero.mpr p.scale_pos.ne'
  have g : scalar j 0 = 0 := by simp [scalar]
  rw [Original.direct_eq,Original.current_eq]
  simp only [Original.direct,Original.grad,Original.current,J,Y,Z,leg,ite_true,
    orig,pair,Original.Bridge.opposite,g,ofReal_zero,ix]
  field_simp
  ring_nf
  simp only [I_sq]
  grind only

lemma drive_eq (k : ℝ) (b : Bool) (x : ℝ) :
    let U := Dyson.leg k b
    source p k false false b x + source p k false true b x =
      drive p (Bulk.power (-ix p.l) x) (U.f x) (x * U.v x) := by
  intro U
  simp [Split.source,srcCoef,Window.charge,drive,vel,U,Split.freq,ix,map_ofNat]
  ring

end MWZ.Fields
