module
public import MWZ.LinkFourth
public import MWZ.LinkFull
public import MWZ.LinkSum
public import MWZ.LinkRegroup
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}

/-- The Dyson sum, before Wick contraction. The mixed terms use the
§6.2 input and both C paths. The light contact vertex is obtained from
the pure fourth Taylor coefficient of the same rotated interaction. -/
def dyson4 (w : Cutoffs) (M : Model) (B : ℂ) (X : Late.Legs) :=
  pureDyson w M B (mom X.p X.q X.r X.s) +
    orders full w M B (mom X.p X.q X.r X.s)

/-- Same object on the explicitly contracted side of §6.2. -/
def contracted4 (w : Cutoffs) (M : Model) (B : ℂ) (X : Late.Legs) :=
  contact w M B (mom X.p X.q X.r X.s) +
    integrals full w M (mom X.p X.q X.r X.s)

theorem contraction (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    dyson4 w M (f 0) X = contracted4 w M (f 0) X := by
  rw [dyson4,fromQuartic,(section62 h w X).2,contracted4]

lemma branch (M : Model) (w : Cutoffs) (X : Late.Legs) (b : Bool)
    {t : ℝ} (ht : inside w t) :
    pureV (physical M X w.ha) X b t +
    mixedV w M (physical M X w.ha) X.p X.q X.r X.s b t =
    onBranch (physical M X w.ha) X.p X.q X.r X.s b t := by
  rw [regroup w M _ X b ht,← tips M X b ht,collect _ _ _ _ _ _ ht.neg]
  rfl

theorem at_latest (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    Has w (dyson4 w M (f 0) X) (fun t =>
      norm4 M.α M.Λ X.p X.q X.r X.s *
        closedNumerator (physical M X w.ha) X.p X.q X.r X.s t) := by
  rw [dyson4,fromQuartic,full_eq h w X]
  have a := tracked h w X
  unfold Tracks at a
  apply ((pure_has h w X).add a).congr
  intro t ht
  rw [← mul_add,← show tr (_ + _) t = _ from congrFun (addTr
    (pureV (physical M X w.ha) X) (mixedV w M (physical M X w.ha) X.p X.q X.r X.s)) t]
  simp only [tr,Fintype.sum_bool,Pi.add_apply,branch M w X _ ht,ph,sign,
    Bool.false_eq_true,ite_true,ite_false,closedNumerator,norm4,overall,W]
  ring

theorem finite_bridge (h : EOM M g pot f v₀) (w : Cutoffs) (hw : w.a ≤ w.b) (X : Late.Legs) :
    dyson4 w M (f 0) X = treeBD M X w.ha w.b := by
  rw [(at_latest h w X).2,integral_const_mul,density w hw]
  rfl

theorem contracted_bridge (h : EOM M g pot f v₀) (w : Cutoffs) (hw : w.a ≤ w.b)
    (X : Late.Legs) : contracted4 w M (f 0) X = treeBD M X w.ha w.b :=
  (contraction h w X).symm.trans (finite_bridge h w hw X)

def cutoffSum (M : Model) (B : ℂ) (X : Late.Legs) {a : ℝ} (ha : a < 0) : Wave :=
  fun b => if hb : b < 0 then dyson4 ⟨a,b,ha,hb⟩ M B X else 0

/-- No finite part is assigned at b = 0. The value on the right is the
ordinary integral of the summed numerator divided by the fourth power. -/
theorem dyson_limit (h : EOM M g pot f v₀) (X : Late.Legs) {a : ℝ} (ha : a < 0) :
    Tendsto (cutoffSum M (f 0) X ha) future (𝓝 (treeBD M X ha 0)) := by
  apply (late_time M X ha).congr'
  filter_upwards [Icc_mem_nhdsLT ha,self_mem_nhdsWithin] with b hb hb'
  have neg : b < 0 := hb'
  rw [cutoffSum,dite_eq_left neg]
  exact (finite_bridge h ⟨a,b,ha,neg⟩ hb.1 X).symm

/-- One bounded solution works for every time window, every generic
four-leg assignment, and the common late-time limit. -/
theorem from_action_to_limit (M : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    ∃ f v : Wave, EOM M g pot f v ∧
      (∀ η, Action.VertexExpansion M.α M.Λ M.M2 M.c M.l (metric η) f) ∧
      Reconstructs M (f 0) ∧
      ∀ X : Late.Legs,
      (∀ w : Cutoffs, w.a ≤ w.b →
        Result full w M (f 0) (mom X.p X.q X.r X.s) ∧
        dyson4 w M (f 0) X = contracted4 w M (f 0) X ∧
        contracted4 w M (f 0) X = treeBD M X w.ha w.b) ∧
      ∀ {a : ℝ} (ha : a < 0), Tendsto (cutoffSum M (f 0) X ha) future (𝓝 (treeBD M X ha 0)) := by
  obtain ⟨_,_,_,f,v,h,hm,hv,_⟩ := Window.from_action M g pot hg
  exact ⟨f,v,h,hm,hv,fun X => ⟨fun w hw =>
    ⟨section62 h w X,contraction h w X,contracted_bridge h w hw X⟩,fun ha => dyson_limit h X ha⟩⟩

end MWZ.Link
