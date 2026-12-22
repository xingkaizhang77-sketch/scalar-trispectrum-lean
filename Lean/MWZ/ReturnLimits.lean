module
public import MWZ.ReturnFinite
/-! Two ordered limits of the actual switched change of field. Allow both rates and the positive inclination to depend on the ultimate endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


/-- First send the common lower clock to minus infinity at fixed upper endpoint.
The outer limit uses arbitrary negative endpoints approaching zero. -/
structure Read (F : Cutoffs → ℝ → ℂ) (z : ℂ) : Prop where
  early : ∀ w, Tendsto (F w) atBot (𝓝 (limUnder atBot (F w)))
  late : ∀ {ι : Type} {l : Filter ι} [l.NeBot] {W : ι → Cutoffs},
    Tendsto (fun i => (W i).b) l future →
      Tendsto (fun i => limUnder atBot (F (W i))) l (𝓝 z)

variable {F G : Cutoffs → ℝ → ℂ} {m n : ℂ}
theorem make {V : Cutoffs → ℂ} (he : ∀ w, Tendsto (F w) atBot (𝓝 (V w)))
    (ht : ∀ {ι : Type} {l : Filter ι} [l.NeBot] {W : ι → Cutoffs},
      Tendsto (fun i => (W i).b) l future → Tendsto (fun i => V (W i)) l (𝓝 m)) :
    Read F m := by
  have s (w : Cutoffs) := (he w).limUnder_eq
  exact ⟨fun w => by rw [s];exact he w, fun h =>
    (ht h).congr' (.of_forall fun _ => (s _).symm)⟩

lemma Read.add (h : Read F m) (g : Read G n) :
    Read (fun w x => F w x + G w x) (m+n) :=
  make (V:=fun w => limUnder atBot (F w) + limUnder atBot (G w))
    (fun w => (h.early w).add (g.early w)) (fun t => (h.late t).add (g.late t))

lemma Read.scale (h : Read F m) (c : ℂ) :
    Read (fun w x => c * F w x) (c*m) :=
  make (V:=fun w => c * limUnder atBot (F w))
    (fun w => (h.early w).const_mul c) (fun t => (h.late t).const_mul c)

structure Schedule where
  angle : Cutoffs → ℝ
  outer : Cutoffs → ℝ → ℝ
  inner : Cutoffs → ℝ → ℝ
  allowed : ∀ w, Allowed (angle w) (angle w)
  left : ∀ w, Tendsto (outer w) atBot (𝓝[≥] (0:ℝ))
  right : ∀ w, Tendsto (inner w) atBot (𝓝[≥] (0:ℝ))

def direct (h : Allowed θ θ) : Schedule where
  angle _ := θ
  outer _ _ := 0
  inner _ _ := 0
  allowed _ := h
  left _ := tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,.of_forall fun _ => le_rfl⟩
  right _ := tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,.of_forall fun _ => le_rfl⟩

variable (p : Model) (S : Schedule)
def integral (j : Vec) (a : Bool) (v : ℝ) (w : Cutoffs) (x : ℝ) :=
  Fields.scaleF p a * change p a v j (ray (clip w x) (S.angle w)) (S.outer w x) (S.inner w x)
    - Branch.subterm p j false a v w

variable (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2) (hl : 0<p.l)
include hj hv in
theorem past_change (a : Bool) (w : Cutoffs) :
    Tendsto (integral p S j a v w) atBot (𝓝 (value p a v j w (S.angle w))) :=
  ((bd_limit p a w (S.allowed w) hj hv _ _ (S.left w) (S.right w)).const_mul
    (Fields.scaleF p a)).sub_const _

include hj hv hl in
theorem result (a : Bool) :
    Read (integral p S j a v) (Fields.extra p (mag j) a v) :=
  make (V:=fun w => value p a v j w (S.angle w)) (past_change p S hj hv a)
    (fun t => late_bd p a hj hv hl t (.of_forall fun _ => S.allowed _))

include hj hv hl in
theorem orders (a : Bool) :
    Read (integral p S j a v) (Fields.extra p (mag j) a v) ∧
    Join.First (fun w => Fields.scaleF p a * Fields.surface p hj w a v w.b -
      Branch.subterm p j false a v w) (Fields.extra p (mag j) a v) :=
  ⟨result p S hj hv hl a, Fields.upper p hj hl hv a⟩
end MWZ.Return
