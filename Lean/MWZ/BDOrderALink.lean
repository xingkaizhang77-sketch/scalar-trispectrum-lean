module
public import MWZ.BDOrderAReturn

/-! Equality of the complete channel on the intermediate contours.
After this return the same analytic mixed line supplies the values and
derivatives at the two endpoints and at every internal ordering switch.
No late-time limit has yet been made in the channel identity. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.LogPlane MWZ.Window MWZ.General.Protocol
open MWZ.Sector (clip)
set_option maxHeartbeats 275000

lemma reads_of_strict {F G : Cutoffs → ℂ} {v : ℂ} (r : SK.Reads F v)
    (h : ∀ w : Cutoffs, w.a < w.b → F w = G w) : SK.Reads G v := by
  have j (a t : ℝ) (ha : 0<a) (ht : a<t) : SK.sampleAt F a t = SK.sampleAt G a t := by
    simp only [SK.sampleAt,dite_eq_left (And.intro ha (ha.trans ht))]
    exact h _ (neg_lt_neg ht)
  have k (a : ℝ) (ha : 0<a) (l : a<1) : a<a⁻¹ := lt_trans l (one_lt_inv₀ ha |>.mpr l)
  have u (e a : ℝ) (ha : 0<a) :
      EqOn (fun t => weightAt e t * SK.sampleAt F a t)
        (fun t => weightAt e t * SK.sampleAt G a t) (Ioc a a⁻¹) :=
    fun _ ht => congrArg _ (j a _ ha ht.1)
  obtain ⟨i,L,b,f⟩ := r
  refine ⟨?_,L,?_,f⟩
  · intro e a he ha l
    have m := intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) (ε:=ℂ)
      (f:=fun t => weightAt e t * SK.sampleAt F a t) (k a ha l).le
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (k a ha l).le).mpr
      ((m.mp (i e a he ha l)).congr_fun (u e a ha) measurableSet_Ioc)
  · intro e he
    apply (b e he).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
    have m := k a ha.1 ha.2
    simp only [SK.observation,InIn.average,j a a⁻¹ ha.1 m, intervalIntegral.integral_of_le m.le,
      setIntegral_congr_fun (μ:=volume) measurableSet_Ioc (u e a ha.1)]

def rotatedEdge {w : Cutoffs} (g : Path w) (p : Model) (j : Vec) (q y a : Bool) (v t : ℝ) :=
  let U := Dyson.leg (mag j) a
  flux a j (fun z => exp (Δ v*z)) (mixed g p j q y a) (LogPlane.edge t) +
    if y then Split.srcCoef p q y / 2 * ((-1/(t:ℂ))^3 * Bulk.power (Δ v) t *
      Bulk.power (ix (Split.freq p q)) t * (U.f*U.f) t) else 0

variable {p : Model} {K : Mom} {s θ d D : ℝ} {j : Vec} (hj : 0<mag j)
  (q y : Bool) {v : ℝ} (hv : v^2=p.m^2)

section
variable {w : Cutoffs} (g : Path w) (hg : sameEnds g (straight w))

include hg hj in
theorem edge_eq (a : Bool) (v t : ℝ) (hw : w.a<w.b) (ht : t ∈ Icc w.a w.b) :
    rotatedEdge g p j q y a v t = Split.localEdge w p hj q y a v t := by
  simp only [rotatedEdge,Split.localEdge,flux_real g hg p hj q y a v hw ht]
end

def Faces (p : Model) (θ : ℝ) (j : Vec) (hj : 0<mag j) (q y : Bool) (v : ℝ) :=
  (∀ a, SK.Reads (fun w => rotatedEdge (bend w θ) p j q y a v w.a) 0) ∧
  SK.Reads (fun w => rotatedEdge (bend w θ) p j q y true v w.b -
    rotatedEdge (bend w θ) p j q y false v w.b) 0 ∧
  ∀ w : Cutoffs, w.a<w.b → ∀ t : ℝ, ∀ h : t∈Icc w.a w.b, ∀ A B C : ℂ,
    let ht : t<0 := h.2.trans_lt w.hb
    let l := Split.restrictTo w.a t w.ha ht
    let r := Split.restrictTo t w.b ht w.hb
    let J := Split.subIntegral w p hj q y
    let F := fun a => rotatedEdge (bend w θ) p j q y a v
    let P := fun d a => Split.contact d p (mag j) q a v
    A * J true v l - B * J false v l + C * (J true v r - J false v r) =
    pinch (Δ v) (Split.coefficient p q y v *
      (A * P l true - B * P l false + C * (P r true - P r false)) +
      C * (F true w.b - F false w.b) - (A * F true w.a - B * F false w.a) +
      ((A-C)*F true t - (B-C)*F false t))

include hv in
theorem faces : Faces p θ j hj q y v := by
  refine ⟨fun a => reads_of_strict (Moving.past_edge p hj q y hv a) ?_,
    reads_of_strict (Moving.future_pair p hj q y hv) ?_,?_⟩
  · intro w hw
    exact (edge_eq (p:=p) hj q y (bend w θ) (anchors w θ) a v _ hw (left_mem_Icc.mpr hw.le)).symm
  · intro w hw
    simp only [edge_eq (p:=p) hj q y (bend w θ) (anchors w θ) _ v _ hw (right_mem_Icc.mpr hw.le)]
  · intro w hw t ht A B C
    simp only [edge_eq (p:=p) hj q y (bend w θ) (anchors w θ) _ v _ hw (right_mem_Icc.mpr hw.le),
      edge_eq (p:=p) hj q y (bend w θ) (anchors w θ) _ v _ hw (left_mem_Icc.mpr hw.le),
      edge_eq (p:=p) hj q y (bend w θ) (anchors w θ) _ v t hw ht]
    exact Split.switching w p hj q y hv t (ht.2.trans_lt w.hb) A B C

def intermediate (w : Cutoffs) (p : Model) (K : Mom) (θ s e : ℝ) :=
  LogPlane.channel (bend w θ) p K s e 0 collapsed

structure Return (p : Model) (K : Mom) (s θ : ℝ) : Prop where
  allTerms : ∀ w e, intermediate w p K θ s e = General.original w p K e
  restored : ∀ w, intermediate w p K θ s 0 =
    Sample.error p K s 0 0 w + two (windowed w) p K s + General.rest w p K
  opening : ∀ w e, 0<e → Tendsto (fun t =>
    contour w p K θ s e t - intermediate (clip w t) p K θ s e) atBot (𝓝 0)
  inner : ∀ j, ∀ hj : 0<mag j, ∀ q y a, ∀ w : Cutoffs, w.a<w.b → ∀ t∈Icc w.a w.b,
    mixed (bend w θ) p j q y a (LogPlane.edge t) = (Split.hard w p hj q y a).f t ∧
    deriv (mixed (bend w θ) p j q y a) (LogPlane.edge t) = t*(Split.hard w p hj q y a).v t
  source : ∀ j, 0<mag j → ∀ q y a, ∀ w : Cutoffs, ∀ z : ℂ,
    Switching.eqOp (LogPlane.V (mag j) p.m) (mixed (Sector.ray w θ) p j q y a) z =
      interaction p z (.mixing q y) * LogPlane.lamp a j y z
  surfaces : ∀ j, ∀ hj : 0<mag j, ∀ q y v, v^2 = p.m^2 → Faces p θ j hj q y v

theorem returned (hθ : Pure.Allowed θ θ)
    (hd : 0<d) (cfg : GeneralDiff.Config d D K) (hs : 0<s) (sm : s≤d/4)
    (eq : mag (K 0 + K 1) = s) (f : General.Fixed p K s) (t : Same p K s) :
    Return p K s θ := by
  have m (w e) : intermediate w p K θ s e = General.original w p K e :=
    (LogPlane.finite _ p K e 0 (anchors w θ) hs (cfg.legal hd)).trans
      ((f.ledger w).regulated cfg eq e)
  refine ⟨m,fun w => (m w 0).trans (t.initial w),?_,?_,?_,?_⟩
  · intro w e he
    simpa only [m] using before_reduction hθ hd cfg hs sm eq f w he
  · intro i hi z b a w hw u hu
    exact ⟨mixed_real _ (anchors w θ) p hi z b a hu,
      mixed_velocity _ (anchors w θ) p hi z b a hw hu⟩
  · intro i hi z b a w u
    exact mixed_source (Sector.ray w θ) a p i hi z b u
  · intro i hi z b v h
    exact faces hi z b h
end MWZ.BDOrderA
