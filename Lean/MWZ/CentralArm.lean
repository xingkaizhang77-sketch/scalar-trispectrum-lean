module
public import MWZ.CentralWedge
/-! Each tag uses the original hard propagator on w, even when the
central integral is split at an interior time. -/
open Complex Set MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) (i j : Vec) (q b : Bool) (v : ℝ)

def scale4 (t : ℝ) := (-1/(t:ℂ))^4

lemma conformal :
    Reg (fun x : ℝ => -1/(x:ℂ)) :=
  continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
    ofReal_ne_zero.mpr (mem_Iio.mp hx).ne

def sourceAt (j : Vec) (q y b : Bool) : Wave :=
  if h : 0 < mag j then fun t => I * MWZ.sign b * multiplier p * Split.test w p h q y b t
  else 0

def body : Tag → Wave
  | .inl z => fun t => scale4 t * Split.direct p i j q z ![b] ![t]
  | .inr (false,y) => sourceAt w p j q y b
  | .inr (true,y) => sourceAt w p i q y b

lemma sourceAt_reg (y : Bool) : Reg (sourceAt w p j q y b) := by
  unfold sourceAt
  split
  · exact continuousOn_const.mul (test_reg w p _ q y b)
  · exact continuousOn_const

lemma body_reg (z : Tag) : Reg (body w p i j q b z) := by
  rcases z with x|⟨_|_,y⟩
  · have h : Reg (fun t => ins p (.charged q x i j) b t) :=
      continuousOn_const.mul (continuous_factor p _)
    exact (conformal.pow 4).mul (((continuousOn_const.mul h).mul
      (leg_cont i (timeFlag x) b).continuousOn).mul (leg_cont j (timeFlag x) b).continuousOn)
  · exact sourceAt_reg w p j q b y
  · exact sourceAt_reg w p i q b y

def waveAt (v : ℝ) (f : Wave) : Wave := fun t => f t * Bulk.power (Δ v) t
lemma wave_reg {f : Wave} (hf : Reg f) : Reg (waveAt v f) :=
  hf.mul (show Reg (Bulk.power (Δ v)) from fun t ht =>
    (power_deriv _ t ht).continuousAt.continuousWithinAt)

def contactAt (t : ℝ) :=
  let U := Dyson.leg (mag j) b
  rhs (Bulk.power (Δ v)) (U.f * U.f) (Bulk.power (ix (freq p q))) t

lemma contact_reg : Reg (contactAt p j q b v) := by
  let U := Dyson.leg (mag j) b
  have h (z : ℂ) : Reg (Bulk.power z) :=
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  exact ((((conformal.pow 4).mul (h _)).mul (h _)).mul (U.cf.mul U.cf))

def plain (f : Wave) (hf : Reg f) : Arm :=
  ⟨f,f,0,hf,hf,by intros; simp⟩

def reduced (y : Bool) : Wave := fun t =>
  I * MWZ.sign b * multiplier p * pinch (Δ v) (coefficient p q y v) * contactAt p j q b v t

def surfaceAt (y : Bool) : Wave :=
  if h : 0 < mag j then fun t =>
    I * MWZ.sign b * multiplier p * pinch (Δ v) (localEdge w p h q y b v t)
  else 0

lemma source_integral (hj : 0 < mag j) (y : Bool) (d : Cutoffs) :
    total d (waveAt v (sourceAt w p j q y b)) =
    I * MWZ.sign b * multiplier p * subIntegral w p hj q y b v d := by
  unfold total subIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [waveAt,sourceAt,dite_eq_left hj,Split.test,lhs]
  ring

def mixedArm (y : Bool) (hv : v^2 = p.m^2) : Arm where
  raw := waveAt v (sourceAt w p j q y b)
  bulk := if 0 < mag j then reduced p j q b v y else 0
  edge := surfaceAt w p j q b v y
  cr := wave_reg v (sourceAt_reg w p j q b y)
  cb := by
    split
    · exact continuousOn_const.mul (contact_reg p j q b v)
    · exact continuousOn_const
  green := by
    intro x t hx ht
    by_cases hj : 0 < mag j
    · let d := restrictTo x t hx ht
      change total d _ = total d _ + _
      rw [source_integral w p j q b v hj y,sub_eq w p hj q y b hv,ite_eq_left hj]
      simp only [surfaceAt,dite_eq_left hj,reduced,total,intervalIntegral.integral_const_mul]
      change _ = _ * contact d p (mag j) q b v + _
      simp only [pinch,d,restrictTo]
      ring
    · simp [hj,sourceAt,surfaceAt,waveAt]

def arm (u : Bool) : Tag → Arm
  | .inl z => plain (waveAt (index p.m u) (body w p i j q b (.inl z)))
      (wave_reg _ (body_reg w p i j q b _))
  | .inr (false,y) => mixedArm w p j q b _ y (Flux.index_sq u p)
  | .inr (true,y) => mixedArm w p i q b _ y (Flux.index_sq u p)

lemma raw_arm (z : Tag) (u : Bool) :
    (arm w p i j q b u z).raw = waveAt (index p.m u) (body w p i j q b z) := by
  rcases z with _|⟨_|_,_⟩ <;> rfl

lemma mono_total (d : Cutoffs) (hd : d.a ≤ d.b) (z : Option Bool) :
    Split.moment d (Split.direct p i j q z) 0 v ![b] =
    total d (waveAt v (body w p i j q b (.inl z))) := by
  rw [mono_eq,show window d = (Dyson.conformal d).measure by rfl,
    Dyson.Chart.integral _ (show (Dyson.conformal d).lo ≤ (Dyson.conformal d).hi from hd)]
  apply intervalIntegral.integral_congr
  intro x _
  change scale4 x * (Split.direct p i j q z ![b] ![x] * Bulk.power (Δ v) x) =
    scale4 x * Split.direct p i j q z ![b] ![x] * Bulk.power (Δ v) x
  exact (mul_assoc _ _ _).symm
end MWZ.Central
