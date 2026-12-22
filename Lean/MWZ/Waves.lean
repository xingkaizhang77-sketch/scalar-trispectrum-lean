module
public import MWZ.Signals
public import Clock.MomentumWave
public import Clock.CollapsedWave

/-! The momentum-dependent projected trees. The two external-soft
channels retain the complex orientation. In the local channel the
time-ordered remainder is the difference of two Wick branch sums. -/
open Complex Clock Clock.InIn QFT.InIn MeasureTheory
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ

/-- The local difference-frequency Wightman entries at a fixed pair
of hard times. X and Y specify the ordering used for the tree. -/
def localBranch (p : End) (m X Y e x y : ℝ) :=
  reduced .collapsed X Y (fun a => p.k (phase a) e x)
    (fun b => conj (p.k (phase (!b)) e y))
    ⟨normSq (BD.late (-m)),normSq (BD.late m)⟩

lemma localBranch_eq (p : End) (m R e x y : ℝ) :
    localBranch p m (-(R*x)) (-y) e x y =
      contour p p R (normSq (BD.late m)) (normSq (BD.late (-m))) e x y := by
  simp only [localBranch,reduce_tree,neg_lt_neg_iff,Modes.exchange_sk,
    contour,phase,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]

/-- Subtract the branch sum with the first endpoint always earlier
from the one ordered at the geometric time ratio. -/
def orderPart (p : End) (m R e x y : ℝ) :=
  localBranch p m (-(R*x)) (-y) e x y - localBranch p m (-1) 0 e x y

lemma orderPart_eq (p : End) (m R e x y : ℝ) :
    orderPart p m R e x y =
      commutator p p R (normSq (BD.late m)) (normSq (BD.late (-m))) e x y := by
  rw [orderPart,localBranch_eq]
  simp only [localBranch,reduce_tree,Modes.exchange_sk,
    contour,phase,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    time_split,InIn.commutator,not_lt_of_ge (by norm_num : (-1:ℝ) ≤ 0)]
  ring

def localAt (p : End) (m R : ℝ) : Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹,
    localBranch p m (-(R*x)) (-y) e x y - orderPart p m R e x y) +
    subtractions p p (normSq (BD.late m)) (normSq (BD.late (-m))) e r

lemma localAt_eq (p : End) (m R : ℝ) :
    localAt p m R = inin p p R (normSq (BD.late m)) (normSq (BD.late (-m))) := by
  funext e r
  simp only [localAt,localBranch_eq,orderPart_eq,inin]

/-- The ordered contribution is sampled at fixed physical times for
all dilations in the test, before removing its common time cutoff. -/
def testedAt (p : End) (m : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  ∫ t in Ordered.window r, Ordered.test (j+5) (fun v =>
    (↑(v^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/v)) * ↑(v*t.2) *
      orderPart p m (1/v) e (v*t.1*t.2) t.2) h ∂Ordered.planeMeasure

lemma testedAt_eq (p : End) (m : ℝ) (j : ℕ) (h : ℝ) :
    testedAt p m j h = Ordered.tested p j (normSq (BD.late m)) (normSq (BD.late (-m))) h := by
  funext e r
  simp only [testedAt,orderPart_eq,Ordered.tested]
  rfl

def fourAt (α c l m R : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let p := Paper.hard α c l m (-m)
  let A := (Ordered.test (j+5) (fun x => (x:ℂ)^Δ (-p.w)*localAt p m (1/x) e r) h +
    testedAt p m j h e r) / (Ordered.detect (j+5) (Δ (-p.w)) * (h:ℂ)^Δ (-p.w))
  let T := (↑(max R R⁻¹):ℂ)^ix p.w * A
  ↑(8*m/Real.pi)*(T + conj T)

theorem fourAt_eq (α c l m R : ℝ) (j : ℕ) (h : ℝ) :
    fourAt α c l m R j h = Paper.collapsedWave α c l m R j h := by
  funext e r
  simp only [fourAt,localAt_eq,testedAt_eq,Paper.collapsedWave,Ordered.oriented]

def fourScan (α c l m : ℝ) (j : ℕ) (h : ℝ) : Reg := fun e r =>
  let p := Paper.hard α c l m (-m)
  let T := (Ordered.test (j+5) (fun x =>
    (↑(x^((3:ℝ)/2)):ℂ) * (x:ℂ)^(-ix l) * (x:ℂ)^ix m * localAt p m (1/x) e r) h +
    testedAt p m j h e r) / (Ordered.detect (j+5) (Δ (-p.w)) * ↑(h^((3:ℝ)/2)))
  ↑(8*m/Real.pi)*(T + conj T)

theorem fourScan_eq (α c l m : ℝ) (j : ℕ) (h : ℝ) :
    fourScan α c l m j h = Paper.collapsedScan α c l m j h := by
  funext e r
  simp only [fourScan,localAt_eq,testedAt_eq,Paper.collapsedScan,Paper.scanOrientation]

/-- The squeezed tree uses the rescaled pair integral in each hard branch. -/
def threeAt (α c l m P : ℝ) : Reg := fun e a =>
  let p := Paper.hard α c l m (-m)
  softGraph .squeezed (fun b => -Paper.pairAt P l m p (phase b) e a)
    (fun j => BD.branch l m j e + BD.dotBranch α (1-c) l m j e) m / (P:ℂ)^3

theorem threeAt_eq (α c l m P : ℝ) : threeAt α c l m P = Paper.squeezedAt α c l m P := by
  funext e a
  simp only [threeAt,softGraph_eq,Paper.squeezedAt,BD.both,BD.softSK,BD.dotSK,
    neg_neg,phase,ite_true,Bool.false_eq_true,ite_false]
  ring

/-- All three hard external legs in soft units, with both soft sources. -/
def diagramDAt (α c l m r t u P e a : ℝ) :=
  softGraph .single
    (fun b => I * Paper.triangleAt P l m r t u (phase b) e a /
      (((P:ℂ)*r)*(P*t:ℂ)*(P*u:ℂ)))
    (fun j => BD.branch l m j e + BD.dotBranch α (1-c) l m j e) m

lemma diagramDAt_eq (α c l m r t u P e a : ℝ) :
    diagramDAt α c l m r t u P e a =
      BD.both α (1-c) l m (-m) e * Paper.quarticAt P l m r t u e a := by
  simp only [diagramDAt,softGraph_eq,Paper.quarticAt,BD.both,BD.softSK,BD.dotSK,neg_neg,
    phase,ite_true,Bool.false_eq_true,ite_false]
  rw [show ∀ p q w : ℂ, I * (I*p/w - I*q/w) = (q-p)/w from by
    intro p q w; ring_nf; simp [I_sq]]
  ring


namespace Dyson
open Clock.Bulk Filter

/-- Keep the momentum-dependent soft mode at the physical integration
time in the two-vertex hard diagram. K denotes the soft momentum. -/
def hardMixAt (w : Cutoffs) {r m : ℝ} (H : Vacuum r m)
    (K l : ℝ) (k : ℕ → ℝ) (i j d : ℕ) :=
  16*I*((k j:ℂ)*k d*k i)^2 * ∑ a : Bool, sign a *
    ∫ x, Paper.softAt K l m x * pairVelocity k j d a x * signedMix w H l k i a x
      ∂(conformal w).measure

lemma hardMixAt_factor (w : Cutoffs) {r m K : ℝ} (H : Vacuum r m)
    (hK : 0 < K) (l : ℝ) (k : ℕ → ℝ) (i j d : ℕ) :
    hardMixAt w H K l k i j d =
      Paper.softAt K l m (-1) * hardMix w H l k i j d := by
  unfold hardMixAt hardMix
  rw [mul_left_comm (Paper.softAt _ _ _ _)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm (Paper.softAt _ _ _ _)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(conformal w).support] with x hx
  rw [Paper.softAt_factor hK (show x < 0 from (conformal w).negative x hx)]
  ring

/-- Common cutoff for all routings, with the soft leg inside each
Dyson integral and the Abel average outside their sum. -/
def measuredAt (l m r t u P : ℝ) : InIn.Reg :=
  if h : 0 < r ∧ 0 < t ∧ 0 < u ∧ m ≠ 0 then
    let k := hardMomenta r t u
    let v := fun {x : ℝ} (hx : 0 < x) => BD.Schlafli.vacuum hx (neg_ne_zero.mpr h.2.2.2)
    SK.observation fun w =>
      hardMixAt w (v h.1) (1/P) l k 0 1 2 + hardMixAt w (v h.2.1) (1/P) l k 1 2 0 +
        hardMixAt w (v h.2.2.1) (1/P) l k 2 0 1
  else fun _ _ => 0

private lemma obs_mul (z : ℂ) (F : Cutoffs → ℂ) (e a : ℝ) :
    SK.observation (fun w => z * F w) e a = z * SK.observation F e a := by
  have eq (t : ℝ) : SK.sampleAt (fun w => z * F w) a t = z * SK.sampleAt F a t := by
    unfold SK.sampleAt
    split
    · rfl
    · rw [mul_zero]
  simp only [SK.observation,InIn.average,eq,mul_left_comm (weightAt e _) z,
    intervalIntegral.integral_const_mul]
  ring

variable {l m r t u P : ℝ}

lemma measuredAt_factor (hp : 0 < P) (l m r t u e a : ℝ) :
    measuredAt l m r t u P e a =
      Paper.softAt (1/P) l (-m) (-1) * measuredLine l m r t u e a := by
  unfold measuredAt measuredLine
  split
  · simp only [hardMixAt_factor _ _ (div_pos one_pos hp),← mul_add,obs_mul]
  · rw [mul_zero]

theorem measuredAt_eq {e a : ℝ} (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hm : m ≠ 0) (he : 0 < e) (ha : 0 < a) (hs : a < 1) :
    measuredAt l m r t u P e a = Paper.triangleAtLine l m r t u P e a := by
  rw [measuredAt_factor hp,measuredLine_eq hr ht hu hm he ha hs]
  simp only [Paper.triangleAtLine,SK.triangleLine,Paper.mixedAt_eq (div_pos one_pos hp),mul_add]

theorem measuredAt_eval {H : ℂ} (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hm : m ≠ 0) (h : Evaluates (SK.triangleLine l m r t u) H) :
    Evaluates (measuredAt l m r t u P) (Paper.softAt (1/P) l (-m) (-1)*H) := by
  obtain ⟨f,hf,g⟩ := Paper.triangleAtLine_eval hp h
  refine ⟨f,fun e he => (hf e he).congr' ?_,g⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs using (measuredAt_eq hp hr ht hu hm he ha hs).symm

end Dyson

/-- Both primitives of the triangle reduction now use the physical
momentum ratio. The second carries its own iterated regulator limits. -/
def singleAt (α c l m r t u P : ℝ) : Reg := fun e a =>
  Bulk.sum (Paper.routed α c l m (-m) (diagramDAt α c l m r t u P e a)
    (BD.both α (1-c) l m (-m) e * Bulk.SK.abel (Dyson.measuredAt l m r t u P)))

theorem singleAt_eq (α c l m r t u P : ℝ) (hp : 0 < P) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    singleAt α c l m r t u P = Paper.physicalSingleAt α c l m r t u P := by
  have h := (Bulk.SK.response_integral hm hl hr ht hu hs ar at' au).1 1 one_pos
  rw [one_mul,one_mul] at h
  have f := Bulk.SK.abel_eq (Dyson.measuredAt_eval hp hr ht hu hm.ne' h)
  have g := Bulk.SK.abel_eq (Paper.triangleAtLine_eval hp h)
  funext e a
  simp only [singleAt,diagramDAt_eq,Paper.physicalSingleAt,f,g]

end MWZ
