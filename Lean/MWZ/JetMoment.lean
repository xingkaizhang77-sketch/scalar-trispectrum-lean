module
public import MWZ.JetMove
/-! Bounds and separate endpoint limits for changes in the past moments
and the two independent Wronskians at the closing surface. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q b : Bool) {v a t : ℝ}

def moment (k : ℝ) (q b : Bool) (U V : Wave) (a : ℝ) :=
  change p k q b true U V a + change p k q b false U V a

lemma read_moment {k r : ℝ} {U V : Wave} (hu : Free k (Δ p.m) U V)
    (hi : Incoming k r U V) (hr : (r:ℂ) = Flux.legSign b) :
    ∃ z, Reads (fun w => moment p k q b U V w.a) z := by
  let R (y : Bool) := Flux.coeffAt p k q b y U V
  have s (y : Bool) : Mean.Safe (R y) :=
    Mean.coefficient hu (Action.mu_pos p.principal).ne' (regular p k q y b)
      (Flux.quad_source p q y k b)
  have z := Flux.coeff_total p q b hu hi hr
  have m := ((s true).add (s false)).sub (stable (R true (-1)+R false (-1)))
  have e : (fun w : Cutoffs => moment p k q b U V w.a) =
      (fun w => R true w.a + R false w.a - (R true (-1)+R false (-1))) := by
    funext w
    simp only [moment,change,R];abel
  rw [e]
  exact ⟨_,m.read (z.sub_const _)⟩

def left (v : ℝ) : Wave :=
  let H := vacuumAt p hj
  form (mag j) v H.u H.du
def right (v : ℝ) : Wave :=
  let H := vacuumAt p hj
  form (mag j) v H.v H.dv
def L (k v : ℝ) := extNorm k * Flux.coef k v
def R (k v : ℝ) := extNorm k * (I * conj (Flux.coef k (-v)))

lemma two (hv : v^2=p.m^2) :
    Tendsto (left p hj v) future (𝓝 (L (mag j) v)) ∧
    Tendsto (right p hj v) future (𝓝 (R (mag j) v)) := by
  let H := vacuumAt p hj
  have hm := (Action.mu_pos p.principal).ne'
  let U := Dyson.leg (mag j) false
  have j0 : Jet U.f U.v (extNorm (mag j)) := light_jet _ _ _ (Dyson.branch_sq false)
  have g := (Flux.test H.free hm j0 v).add ((Flux.mode_limit hj hm hv).const_mul (extNorm (mag j)))
  have h := (Flux.test H.negative hm j0 v).add ((Flux.dual hj hm hv).const_mul (extNorm (mag j)))
  simp only [zero_add] at g h
  constructor
  · apply g.congr
    intro t
    exact sub_add_cancel _ _
  · apply h.congr
    intro t
    exact sub_add_cancel _ _

def one (a : ℝ) :=
  let H := vacuumAt p hj
  moment p (mag j) q true H.v H.dv a
def other (a : ℝ) :=
  let H := vacuumAt p hj
  moment p (mag j) q false H.u H.du a
def C (v : ℝ) := Moving.phase b * multiplier p / (2*Δ v)*2

lemma error_zero (hv : v^2 = p.m^2) :
    Reads (fun w => C p b v *
      ((left p hj v w.b - L (mag j) v) * one p hj q w.a -
       (right p hj v w.b - R (mag j) v) * other p hj q w.a)) 0 := by
  let H := vacuumAt p hj
  obtain ⟨_,f⟩ := read_moment p q true H.negative H.negData.incoming
    (by simp [Flux.legSign,Dyson.branchSign])
  obtain ⟨_,g⟩ := read_moment p q false H.free H.posData.incoming
    (by simp [Flux.legSign,Dyson.branchSign])
  obtain ⟨l,r⟩ := two p hj hv
  have h := ((timed f (l.sub_const (L (mag j) v))).add
    ((timed g (r.sub_const (R (mag j) v))).scale (-1))).scale (C p b v)
  simp only [sub_self,zero_mul,mul_zero,zero_add] at h
  convert h using 1
  funext w
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,neg_one_mul,← sub_eq_add_neg]
  rfl
end MWZ.Surface
