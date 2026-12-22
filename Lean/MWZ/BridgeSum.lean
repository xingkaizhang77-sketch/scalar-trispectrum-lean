module
public import MWZ.LinkCertificate
public import MWZ.LateTotal

/-! Connect the two estimates before removing the common time cutoff.
Approximate only the 98 selected exchange entries. All complementary
placements and the light contact term are kept exactly. -/
open Filter Clock Clock.Bulk MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def replaced (p : Model) (X : MWZ.Late.Legs) (s : ℝ) (w : Cutoffs) :=
  let k := mom X.p X.q X.r X.s
  pureDyson w p p.BG k + (leadingOrders Window.collapsed w p s k +
    orders otherCollapsed w p p.BG k)

theorem difference_full {p : Model} {g : Action.Grad} {pot f v : Wave}
    (h : EOM p g pot f v) (X : MWZ.Late.Legs) (s : ℝ) (w : Cutoffs) :
    dyson4 w p p.BG X - replaced p X s w =
      residual p (mom X.p X.q X.r X.s) s w := by
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have a : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have e := two_ledgers h w X
  rw [a,collapsed_part] at e
  dsimp only [dyson4,replaced,Window.Late.residual]
  rw [e]
  abel

/-- The full four-leg sum and the sum with those internal lines
replaced both have ordinary (non-finite-part) future limits. -/
theorem common_replacement (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {L d D : ℝ} (l : 0 < L) (hd : 0 < d) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ X : MWZ.Late.Legs,
      HardBand d D (mom X.p X.q X.r X.s) → mag (X.p + X.q) = s →
      (∀ b : ℝ, ∀ hb : b < 0, ‖cutoffSum p p.BG X (neg_lt_zero.mpr l) b -
        replaced p X s (cut l hb)‖ ≤ C*s^2) ∧
      Tendsto (cutoffSum p p.BG X (neg_lt_zero.mpr l)) future
        (𝓝 (MWZ.Late.treeBD p X (neg_lt_zero.mpr l) 0)) ∧
      ∃ y : ℂ, Tendsto (throughCut l (replaced p X s)) future (𝓝 y) ∧
        ‖MWZ.Late.treeBD p X (neg_lt_zero.mpr l) 0 - y‖ ≤ C*s^2 := by
  obtain ⟨_,f,v,h,_,_,fin⟩ := certificate p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have a : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  obtain ⟨C,hC,he⟩ := collapsed_internal p g pot hg l hd hD
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with s hs
  intro X band norm
  have cons : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  have j := hs _ band cons norm
  have t := ((fin X).2 (neg_lt_zero.mpr l)).2
  rw [a] at t
  refine ⟨?_,t,?_⟩
  · intro b hb
    rw [cutoffSum,dite_eq_left hb]
    exact (show ‖dyson4 (cut l hb) p p.BG X - replaced p X s (cut l hb)‖ ≤ C*s^2 by
      rw [difference_full h]
      exact j.uniform b hb)
  obtain ⟨z,zlim,hz⟩ := j.exists_limit
  refine ⟨_,(t.sub zlim).congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have n : b < 0 := hb
    rw [cutoffSum,throughCut,throughCut,dite_eq_left n,dite_eq_left n,dite_eq_left n,
      ← difference_full h X s (cut l n)]
    exact sub_sub_cancel _ _
  · rwa [sub_sub_cancel]

end MWZ.Link
