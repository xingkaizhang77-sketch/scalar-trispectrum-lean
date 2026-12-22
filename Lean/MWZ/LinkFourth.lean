module
public import MWZ.LinkContact
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late Asymptotics
/-- Extract the fourth light-field coefficient from the rotated
interaction, with no heavy fluctuation. At zero fluctuation the two
background phases are inverse phases. -/
def fourth (M : Model) (B z u : ℂ) :=
  limUnder (𝓝[≠] (0:ℂ)) fun x =>
    (Action.perturbed M.c M.α M.Λ M.l z u B (conj B) 1 0 0 0 0 x 0 -
      pure3 M.c M.α M.Λ M.l B (conj B) 1 0 0 x) / x^4

lemma fourth_eq (M : Model) (B z u : ℂ) (hz : z*u=1) :
    fourth M B z u = M.α * (B + conj B) / (24*(M.Λ:ℂ)^4) := by
  let r := (M.α:ℂ) * (B + conj B) / (24*(M.Λ:ℂ)^4)
  have h := pure_contact M.c M.α M.Λ M.l z u B (conj B) 1 0 0 hz
  have s := ((h.trans_isLittleO (isLittleO_pow_pow (show 4 < 5 by decide))).tendsto_div_nhds_zero).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have d := s.add_const r
  rw [zero_add] at d
  apply Tendsto.limUnder_eq
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n : x ≠ 0 := hx
  dsimp [r]
  field_simp
  ring

def quarticFromAction (M : Model) (B : ℂ) (k : Mom) : Weights 1 :=
  ⟨fun _ t => fourth M B (Window.z M t) (conj (Window.z M t)),
   fun n => Window.external (k n) false,fun _ _ => 0⟩

def pureDyson (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) :=
  dyson (window w) quartic (quarticFromAction M B k)

lemma fromQuartic (w : Cutoffs) (M : Model) (B : ℂ) (k : Mom) :
    pureDyson w M B k = contact w M B k := by
  have e : quarticFromAction M B k = quarticWeights M B k := by
    unfold quarticFromAction quarticWeights
    congr 1
    funext i t
    apply fourth_eq
    rw [show Window.z M t = Modes.osc M.l (-t) from Action.conformal _ _]
    unfold Modes.osc
    rw [← exp_conj,← exp_add]
    simp [ix]
  rw [pureDyson,contact,e]
end MWZ.Link
