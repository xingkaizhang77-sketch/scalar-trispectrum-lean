module
public import MWZ.CommonABDInner
/-! Fixed closing time, either orientation. The function of the outer
complex time is obtained from the genuine ordered inner integrals. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC
open MWZ.BDOrderA.Native (lineFn innerBD extend identify unicity outside_grade line_grade lifting)
open MWZ.LogPlane
variable {p : Model} {P : Bool → Wave} {i j : Vec} {k v b x e : ℝ} {a q : Bool}
set_option maxHeartbeats 550000

def directLine (p : Model) (k : ℝ) (q a : Bool) (θ T b : ℝ) (z : ℂ) :=
  let J := fun d w => pref p * BDOrderBC.ordered p k d (soft p k) θ T b w
  if q then conj (J (!a) (conj z)) else J a z

lemma original_line (p : Model) (j : Vec) (q a : Bool) (θ : ℝ) (w : Cutoffs) (z : ℂ) :
    directLine p (mag j) q a θ w.a w.b z = innerBD p j q a θ w z := rfl

def corner (p : Model) (k : ℝ) (q a : Bool) (b : ℝ) (z : ℂ) :=
  if q then conj (pref p * lineB p k (!a) b (conj z))
  else pref p * lineB p k a b z

theorem corner_limit (p : Model) (hk : 0<k) (q a : Bool) :
    ∀ᶠ θ in pos0, ∀ b z, Tendsto (fun T => directLine p k q a θ T b z)
      atBot (𝓝 (corner p k q a b z)) := by
  cases q
  · filter_upwards [ordered_fixed p hk a] with θ t
    exact fun b z => (t b z).const_mul _
  · filter_upwards [ordered_fixed p hk (!a)] with θ t
    exact fun b z => continuous_star.continuousAt.tendsto.comp ((t b (conj z)).const_mul _)

theorem corner_identity (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j)
    (q a : Bool) (hb : b<0) :
    corner p (mag j) q a b = fun z => BDOrderA.Native.extend (lineFn p j q a) z -
      defect p (mag j) q a b * small p a (mag j) z := by
  have g := lifting (line_grade hj q a hp ha)
  have d := (g.grade.sub ((small_mode p a hj).grade.scale (defect p (mag j) q a b))).diff
  have := SoftRetarded.path_limit.neBot
  symm
  cases q
  · have r := fixed_lift hp ha hj a hb
    apply unicity (W:=fun t => removed p P a (mag j) t - pref p * CommonBC.miss p (mag j) a b t)
      _ (show BDOrderA.Native.extendsTo _ _ from ⟨r.grade.diff,r.real⟩)
    refine ⟨d,fun t ht => ?_⟩
    dsimp only
    rw [g.real _ ht,(small_mode p a hj).real _ ht,lineFn,(hp.actual j hj a t ht).limUnder_eq,
      defect,ite_eq_right Bool.false_ne_true,CommonBC.miss]
    unfold removed; ring
  have r := fixed_lift hp ha hj (!a) hb
  have f : Differentiable ℂ (corner p (mag j) true a b) := by
    intro z
    change DifferentiableAt ℂ (fun u => conj (pref p * lineB p (mag j) (!a) b (conj u))) z
    simpa only [Function.comp_def,starRingEnd_self_apply] using!
      (r.grade.diff (conj z)).conj_conj
  apply unicity (W:=fun t => conj (removed p P (!a) (mag j) t -
    pref p * CommonBC.miss p (mag j) (!a) b t))
  · refine ⟨d,fun t ht => ?_⟩
    dsimp only
    rw [g.real _ ht,(small_mode p a hj).real _ ht,lineFn,
      (ExchangeBox.line_limit hp hj a ht).1.limUnder_eq,(ExchangeBox.line_limit hp hj a ht).2,
      defect,ite_eq_left rfl,CommonBC.miss,map_sub]
    unfold removed
    simp only [map_mul,edge_mode]
    ring
  · refine ⟨f,fun t ht => ?_⟩
    rw [corner,ite_eq_left rfl,show conj (LogPlane.edge t) = LogPlane.edge t by simp [LogPlane.edge]]
    exact congrArg conj (r.real t ht)

def finiteFn (p : Model) (i j : Vec) (q a : Bool) (v θ b : ℝ) (z : ℂ) :=
  BDOrderA.Native.extend (Split.outside p i a v) z *
    limUnder atBot (fun T => directLine p (mag j) q a θ T b z) / eta z ^ 4

def witness (p : Model) (i j : Vec) (a : Bool) (v : ℝ) (z : ℂ) :=
  BDOrderA.Native.extend (Split.outside p i a v) z * small p a (mag j) z / eta z ^ 4

def extra (p : Model) (i j : Vec) (a : Bool) (v : ℝ) (x : ℝ) :=
  Split.outside p i a v x * rightMode p a (mag j) x / (x:ℂ)^4

lemma witness_kind (p : Model) (hi : 0<mag i) (hj : 0<mag j) (a : Bool) (v : ℝ) :
    Lift a (-mag i) (extra p i j a v) (witness p i j a v) := by
  have h := ((lifting (outside_grade (p:=p) hi a v)).mul (small_mode p a hj)).div_time 4
  rw [add_zero] at h
  exact h

theorem finite_eq (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (q a : Bool) (v : ℝ) :
    ∀ᶠ θ in pos0, ∀ b<0, finiteFn p i j q a v θ b =
      fun z => BDOrderA.Native.extend (BDOrderA.Native.mixedFn p i j q a v) z -
        defect p (mag j) q a b * witness p i j a v z := by
  have g := ((lifting (outside_grade (p:=p) hi a v)).mul
    (lifting (line_grade hj q a hp ha))).div_time 4
  have u := identify (W:=BDOrderA.Native.mixedFn p i j q a v) g.grade.diff (by
    intro t ht
    rw [g.real _ ht,BDOrderA.Native.mixedFn]
    ring)
  filter_upwards [corner_limit p hj q a] with θ d
  intro b hb
  funext z
  rw [finiteFn,(d b z).limUnder_eq,corner_identity hp ha hj q a hb,witness,u]
  ring

end MWZ.CommonA
