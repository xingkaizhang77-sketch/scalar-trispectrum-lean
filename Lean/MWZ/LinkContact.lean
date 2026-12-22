module
public import MWZ.LinkPlan
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late QFT.InIn
def quartic : Layout 1 :=
  ⟨[1,1,1,1],![[1,1,1,1]],List.replicate 24
    [.leg 0 0, .leg 1 0, .leg 2 0, .leg 3 0]⟩
set_option maxHeartbeats 4200000 in
theorem valid4 : quartic.Valid := by unfold Layout.Valid; decide +kernel

def quarticWeights (M : Model) (B : ℂ) (k : Mom) : Weights 1 :=
  ⟨fun _ _ => M.α * (B + conj B) / (24 * (M.Λ:ℂ)^4),
   fun n => Window.external (k n) false,fun _ _ => 0⟩

def contact (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) :=
  dyson (window w) quartic (quarticWeights M B k)

def pureV (S : Setup) (X : Late.Legs) : V :=
  fun b t => contactCoeff S * lightProd X.p X.q X.r X.s b t

lemma four_read (M : Model) (B : ℂ) (k : Mom) (b : Signs 1) (t : Times 1) :
    reading quartic (quarticWeights M B k) b t =
    ph (b 0) * ((M.α:ℂ) * (B + conj B) / (M.Λ:ℂ)^4) *
      Window.external (k 0) false (b 0) (t 0) * Window.external (k 1) false (b 0) (t 0) *
      Window.external (k 2) false (b 0) (t 0) * Window.external (k 3) false (b 0) (t 0) := by
  simp [reading,quartic,quarticWeights,vertexProduct,bond,phase_sign,ph]
  ring

lemma pure_has {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) :
    Has w (contact w M (f 0) (mom X.p X.q X.r X.s))
      (fun t => overall M X.p X.q X.r X.s * tr (pureV (physical M X w.ha) X) t) := by
  have eq := ((Action.settles h.1 M.scale_pos M.principal h.2.1).2.2.2 h.2.2).1
  have e : f 0 = M.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  let k := mom X.p X.q X.r X.s
  have a : ok w (reading quartic (quarticWeights M (f 0) k)) := by
    intro b
    simp only [funext (four_read M (f 0) k b)]
    have ev := continuous_apply (A := fun _ : Fin 1 => ℝ) 0
    exact ((((continuous_const.mul ((leg_cont (k 0) false (b 0)).comp ev)).mul
      ((leg_cont (k 1) false (b 0)).comp ev)).mul ((leg_cont (k 2) false (b 0)).comp ev)).mul
      ((leg_cont (k 3) false (b 0)).comp ev)).continuousOn
  rw [contact,order_to_sk _ valid4]
  apply (sk_latest a).congr
  intro t _
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero,sector,sk_zero,sub,four_read,put,Fin.insertNth_apply_same,tr,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have bg := background_factor M X w.ha
  have hb : (M.α:ℂ) * (f 0 + conj (f 0)) =
      (M.α:ℂ)^2 * contactCoeff (physical M X w.ha) := by
    rw [bg,e,bg_star,add_comm]
    rfl
  simp only [k,mom,hb,pureV,overall,lightProd,Late.ext,
    (ext_light X.p (X.nonzero _ (by simp)) b t).1,
    (ext_light X.q (X.nonzero _ (by simp)) b t).1,
    (ext_light X.r (X.nonzero _ (by simp)) b t).1,
    (ext_light X.s (X.nonzero _ (by simp)) b t).1,K]
  ring
end MWZ.Link
