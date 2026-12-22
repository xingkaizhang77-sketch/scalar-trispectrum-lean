module
public import MWZ.CutLedger
/-! Compare the complete contracted finite integral to the reduced clock
integral without postulating that their difference has zero clock content. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late MWZ.Window.Split

def complementary (w : Cutoffs) (p : Model) (k : Mom) :=
  pureDyson w p p.BG k + orders otherCollapsed w p p.BG k

def remainder (p : Model) (X : MWZ.Late.Legs) (ks e r : ℝ) (j : ℕ) (h : ℝ) (w : Cutoffs) :=
  let k := mom X.p X.q X.r X.s
  complementary w p k +
    (timeOrder w p k - Ray.tail p e r (mag X.q) (mag X.s) j h) +
    (if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p ks k else 0) +
    changeWindow w p ks e r k - gradients w p ks k + surfaces w p ks k

variable {p : Model} {g : Action.Grad} {pot f v : Wave} {X : MWZ.Late.Legs}
    {d D ks r : ℝ} (e : ℝ) (j : ℕ) (h : ℝ)
    (hd : 0 < d) (band : HardBand d D (mom X.p X.q X.r X.s))
    (equal : equalPairs X) (mass : mag (X.p + X.q) = ks) (hs : 0 < ks)
    (hr : 0 < r) (hu : r < 1)

include hd band equal mass hs hr hu
set_option maxHeartbeats 900000 in
theorem exact_clock {w : Cutoffs} (hw : w.a ≤ w.b) :
    replaced p X ks w =
      Ray.clockIntegral p ks (mag X.q) (mag X.s) j h e r + remainder p X ks e r j h w := by
  have z : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  have a := ninety_eight w p hs hd band z mass
  have b := exact_split w p ks e r hw hr hu hs
    (hd.trans_le (band 1 (by decide)).1) (hd.trans_le (band 3 (by decide)).1) equal.1 equal.2
  simp only [replaced,a,b,remainder,complementary,Ray.clockIntegral,mom]
  abel

set_option maxHeartbeats 900000 in
theorem full_identity (A : EOM p g pot f v) {w : Cutoffs} (hw : w.a ≤ w.b) :
    contracted4 w p p.BG X =
      Ray.clockIntegral p ks (mag X.q) (mag X.s) j h e r +
      remainder p X ks e r j h w + residual p (mom X.p X.q X.r X.s) ks w := by
  have eq := ((Action.settles A.1 p.scale_pos p.principal A.2.1).2.2.2 A.2.2).1
  have a : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have c := contraction A w X
  rw [a] at c
  rw [← c,← exact_clock e j h hd band equal mass hs hr hu hw,← difference_full A]
  abel

omit band equal mass hs in
theorem finite_late (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {L : ℝ} (l : 0 < L) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ks in 𝓝[>] (0:ℝ), ∀ X : MWZ.Late.Legs,
      HardBand d D (mom X.p X.q X.r X.s) → mag (X.p + X.q) = ks → equalPairs X →
      ∃ y : ℂ, Tendsto (throughCut l (remainder p X ks e r j h)) future (𝓝 y) ∧
        ‖MWZ.Late.treeBD p X (neg_lt_zero.mpr l) 0 -
          (Ray.clockIntegral p ks (mag X.q) (mag X.s) j h e r + y)‖ ≤ C*ks^2 := by
  obtain ⟨C,c,U⟩ := common_replacement p g pot hg l hd hD
  refine ⟨C,c,?_⟩
  filter_upwards [U,self_mem_nhdsWithin] with ks u hz
  intro X B M E
  obtain ⟨z,t,b⟩ := (u X B M).2.2
  let R := Ray.clockIntegral p ks (mag X.q) (mag X.s) j h e r
  refine ⟨z-R,?_,?_⟩
  · apply (t.sub_const R).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (neg_lt_zero.mpr l))] with x hx vx
    change x < 0 at hx
    rw [throughCut,throughCut,dite_eq_left hx,dite_eq_left hx,
      exact_clock e j h hd B E M hz hr hu (show (Window.Late.cut l hx).a ≤ (Window.Late.cut l hx).b from le_of_lt vx)]
    change R + _ - R = _
    abel
  · change ‖MWZ.Late.treeBD p X (neg_lt_zero.mpr l) 0 - (R + (z-R))‖ ≤ C*ks^2
    rw [add_sub_cancel]
    exact b
end MWZ.Link
