module
public import MWZ.CentralWindow
/-! Remove the soft basis explicitly at coincidence. The functions G
inside the hard contractions are left untouched. -/
open Complex Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) (i j : Vec) (q b u : Bool)

def mixContact (v : ℝ) (y : Bool) (t : ℝ) :=
  if 0 < mag j then
    let U := Dyson.leg (mag j) b
    I * MWZ.sign b * multiplier p * pinch (Δ v) (coefficient p q y v) *
      rhs 1 (U.f*U.f) (Bulk.power (ix (freq p q))) t
  else 0

def mixFlux (v : ℝ) (y : Bool) (t : ℝ) :=
  if h : 0 < mag j then
    let U := Dyson.leg (mag j) b
    let G := Split.hard w p h q y b
    I * MWZ.sign b * multiplier p * pinch (Δ v)
      (flux (Δ v) 1 U.f U.v G.f G.v t +
       if y then srcCoef p q y / 2 * ((-1/(t:ℂ))^3 *
         Bulk.power (ix (freq p q)) t * (U.f*U.f) t) else 0)
  else 0

def neutral : Tag → Wave
  | .inl x => body w p i j q b (.inl x)
  | .inr (false,y) => mixContact p j q b (index p.m u) y
  | .inr (true,y) => mixContact p i q b (index p.m u) y

def fluxAt : Tag → Wave
  | .inl _ => 0
  | .inr (false,y) => mixFlux w p j q b (index p.m u) y
  | .inr (true,y) => mixFlux w p i q b (index p.m u) y

lemma stripBulk (x : Tag) (t : ℝ) :
    (arm w p i j q b u x).bulk t =
    neutral w p i j q b u x t * Bulk.power (Δ (index p.m u)) t := by
  rcases x with _|⟨_|_,y⟩
  · rfl
  all_goals
    simp only [arm,mixedArm,neutral,mixContact]
    split <;> simp only [reduced,contactAt,rhs,Pi.one_apply,Pi.zero_apply] <;> ring

lemma stripEdge (x : Tag) (t : ℝ) :
    (arm w p i j q b u x).edge t =
    fluxAt w p i j q b u x t * Bulk.power (Δ (index p.m u)) t := by
  rcases x with _|⟨_|_,y⟩
  · simp [arm,plain,fluxAt]
  all_goals
    simp only [arm,mixedArm,surfaceAt,fluxAt,mixFlux]
    split
    · cases y <;> simp only [localEdge,boundary,flux,pinch,Pi.one_apply,
        Bool.false_eq_true,ite_true,ite_false] <;> ring
    · simp

lemma equal_powers {t : ℝ} (ht : t < 0) :
    Bulk.power (Δ (index p.m u)) t * Bulk.power (Δ (index p.m (!u))) t = (↑(-t):ℂ)^3 := by
  have h : (↑(-t):ℂ) ≠ 0 := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  have d : Δ (index p.m u) + Δ (index p.m (!u)) = ↑(3:ℕ) := by
    rw [Flux.index_not]
    simp only [Δ,ix,ofReal_neg]
    push_cast
    ring
  simp only [Bulk.power,← cpow_add _ _ h,d,cpow_natCast]

def contracted (k l : Vec) (x z : Tag) (t : ℝ) :=
  (↑(-t):ℂ)^3 * (fluxAt w p k l (!q) b (!u) z t * neutral w p i j q b u x t -
    body w p k l (!q) b z t * fluxAt w p i j q b u x t)

theorem coincidence (k l : Vec) (x z : Tag) :
    coincident w (arm w p i j q b u x) (arm w p k l (!q) b (!u) z) =
      total w (contracted w p i j q b u k l x z) := by
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [contracted,stripEdge,stripBulk,raw_arm,waveAt,
    ← equal_powers p u (InIn.negInterval w.ha w.hb ht)]
  ring
end MWZ.Central
