module
public import MWZ.CommonBCAnchor
public import MWZ.CommonABDGeneric
/-! The charged source has one unmixed light pair or one actual inner
mixed line. Both the latter and the soft line close at the same b. -/
open Complex hiding eta
open Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}
open MWZ.CommonBC
variable {m : ℝ} {j : Vec} {K : Mom} {q : ℝ}

variable {Y M : Bool → Wave} {S : Bool → Hol}
set_option maxHeartbeats 700000

open MWZ.CommonA (corner directLine common_line)
variable {c : Bool} {o : Option Bool}

def force (p : Model) (c : Bool) (k t : ℝ) (i : Vec) (b : ℝ) (d : Bool) : Hol :=
  if c then fun z => extend (vel (Dyson.leg t d).v) z * corner p (mag i) true d b z
  else extend (ExchangeCharged.source p false k t i d)

def traceLine (S : Bool → Hol) (d : Bool) (u : ℝ) := S d (LogPlane.edge u)

lemma force_lift (hp : Physical p P) (ha : p.α≠0) (k : ℝ) (ht : 0<t) (hi : 0<mag i)
    (c : Bool) (hb : b<0) (d : Bool) :
    Lift d (-t) (traceLine (force p c k t i b) d) (force p c k t i b d) ∧
    ∀ x≤b, traceLine (force p c k t i b) d x = sourceAt p c k t i b d x := by
  refine ⟨⟨?_,fun _ _ => rfl⟩,?_⟩
  · cases c
    · exact (forces hp ha false ht hi k d).lift.grade
    obtain ⟨_,l⟩ := (common_line hp ha hi true d).exists
    have g := ((light_v d ht).tneg.lift.grade.mul (l b hb).2.1)
    rw [add_zero] at g
    exact g
  intro x hx
  cases c
  · exact (forces hp ha false ht hi k d).lift.real x (hx.trans_lt hb)
  obtain ⟨_,l⟩ := (common_line hp ha hi true d).exists
  simp only [traceLine,force,sourceAt,↓reduceIte,
    (light_v d ht).tneg.lift.real _ (hx.trans_lt hb),reversedAt,((l b hb).2.2 x hx).limUnder_eq]

def charged (p : Model) (c : Bool) (k t : ℝ) (i : Vec) (a : Bool) (b : ℝ) :=
  anchored p k a (force p c k t i b) b

lemma charge_real (hp : Physical p P) (ha : p.α≠0) (hk : 0<k) (ht : 0<t)
    (hi : 0<mag i) (h : k<t+mag i) (c a : Bool) (hx : x≤b) (hb : b<0) :
    charged p c k t i a b (LogPlane.edge x) =
    limited p k a b (sourceAt p c k t i b) x := by
  have l := force_lift hp ha k ht hi c hb
  have m := (prepare hp ha hk ht hi h a).eval hp hi c hx hb
  rw [limited,m.limit.limUnder_eq]
  exact anchor_edge hk (fun d => (l d).1) (neg_lt_zero.mpr ht) hx hb
    (m.congr (fun d y hy => ((l d).2 y hy).symm))

def softEnd (p : Model) (q : ℝ) (a : Bool) (b : ℝ) (z : ℂ) :=
  subtractLine p q z (corner p q false a b z)

lemma soft_real (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i)
    (a : Bool) (hx : x≤b) (hb : b<0) :
    softEnd p (mag i) a b (LogPlane.edge x) = centeredAt p i a b x := by
  obtain ⟨_,l⟩ := (common_line hp ha hi false a).exists
  have ht := hx.trans_lt hb
  rw [softEnd,subtractLine,centeredAt,CommonBC.finite,((l b hb).2.2 x hx).limUnder_eq,
    External.particular,localTerm,Bulk.power,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),LogPlane.edge,
    ← ofReal_log (neg_pos.mpr ht).le]
  ring

lemma soft_grade (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i)
    (a : Bool) (hb : b<0) : Grade a (softEnd p (mag i) a b) 0 := by
  obtain ⟨_,l⟩ := (common_line hp ha hi false a).exists
  have j := ((timePower a (ix (-p.l))).scale
    (pref p * SoftRetarded.weight (-p.l) p.m I (extNorm (mag i))))
  exact ((l b hb).2.1.sub j).scale ((softScale p (mag i))⁻¹ / pref p)

def native (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (b : ℝ) (z : ℂ) :=
  connected p K o a z (charged p o.isSome (ExchangeCharged.diagonal K q o) (currentT K o)
    (K 1) a b z) (softEnd p q a b z)

lemma native_diff (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) (hb : b<0) :
    Differentiable ℂ (native p K q o a b) := by
  have u : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  have g := soft_grade hp ha u a hb
  rw [Triad.radial hq] at g
  have n := force_lift hp ha (ExchangeCharged.diagonal K q o) (l.tpos o) l.m o.isSome hb
  have r := graded (l.d o) (fun d => (n d).1) p a (neg_lt_zero.mpr (l.tpos o))
    (gap p (ExchangeCharged.diagonal K q o) a (force p o.isSome (ExchangeCharged.diagonal K q o) (currentT K o) (K 1) b) b)
  exact (((((plane_bound (l.rpos o) a).mul r).scale
    (amplitude p o.isSome a (currentR K o))).div_time 2).mul g).diff

lemma native_real (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) (e : ℝ) (hx : x≤b) (hb : b<0) :
    commonCurrent p K q o a e b x =
      damping e (-x) * native p K q o a b (LogPlane.edge x) := by
  have m := prepare hp ha (l.d o) (l.tpos o) l.m (l.ineq o) a
  have u : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  have h := soft_real hp ha u a hx hb
  rw [Triad.radial hq] at h
  rw [commonCurrent,(read_at hp ha l m e hx hb).2.limUnder_eq,native,connected,h,
    charge_real hp ha (l.d o) (l.tpos o) l.m (l.ineq o) o.isSome a hx hb,
    planeWave,edge_eta (hx.trans_lt hb),
    show -I * ↑(currentR K o) * Dyson.branchSign a = -I * Dyson.branchSign a * ↑(currentR K o) by ring]
  unfold visible CommonBC.outer ExchangeCarrier.speed
  ring

end MWZ.CommonRay
