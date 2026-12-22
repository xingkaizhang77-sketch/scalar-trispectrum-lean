module
public import MWZ.SyncedPastAnchor
/-! A. The full collapsed channel and raw equal-leg reference already
carry a single finite past cutoff. Synchronize the remaining nested
moving mixed arms, including their reference subtractions. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

open MWZ.FiniteCollapsed MWZ.Window.Split
variable {p : Model} {P : Bool → Wave} {K : Mom} {i j : Vec}
open MWZ.BDOrderA.Native (lifting outside_grade)
open MWZ.BoundaryAgreement (Fixed)
open MWZ.General (average2)

def mixed (p : Model) (i j : Vec) (q a : Bool) (v b : ℝ) : Family :=
  fun θ T z => BDOrderA.Native.extend (Split.outside p i a v) z *
    line p (mag j) q a b θ T z / eta z ^ 4

lemma mixed_same (p : Model) (hi : 0<mag i) (hj : 0<mag j)
    (q a : Bool) (v b : ℝ) :
    Same b (drawn a (mixed p i j q a v)) (CommonA.ray p i j q a v) := by
  have t := ((static (lifting (outside_grade (p:=p) hi a v)).grade).mul
    (leaf p hj q a b)).div_time 4
  apply contour_same t (by linarith)
  filter_upwards [CommonA.corner_limit p hj q a] with θ u
  intro T
  have m : CommonA.finiteFn p i j q a v θ b =
      fun z => BDOrderA.Native.extend (Split.outside p i a v) z *
        CommonA.corner p (mag j) q a b z / eta z ^ 4 := by
    funext z
    rw [CommonA.finiteFn,(u b z).limUnder_eq]
  simp only [CommonA.ray,m]

def side (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  average2 (BoundaryFlat.raw p j q a v θ w) (BoundaryFlat.raw p i q a v θ w) +
    (BDOrderA.Native.direct p i j q a v θ w -
      average2 (BDOrderA.Native.direct p (-j) j q a v θ w) (BDOrderA.Native.direct p (-i) i q a v θ w)) +
    (drawn a (mixed p i j q a v) θ w - drawn a (mixed p (-j) j q a v) θ w) +
    (drawn a (mixed p j i q a v) θ w - drawn a (mixed p (-i) i q a v) θ w)

lemma side_same (p : Model) (hi : 0<mag i) (hj : 0<mag j)
    (q a u : Bool) (hb : b<0) :
    Same b (side p i j q a (index p.m u)) (CommonA.raySide p i j q a (index p.m u)) := by
  let v := index p.m u
  have ni : 0<mag (-i) := by rwa [mag_flip]
  have nj : 0<mag (-j) := by rwa [mag_flip]
  have d := exact_same (BDOrderA.Native.minus (BDOrderA.Native.direct_rel p hi hj q a v)
    (BDOrderA.Native.mean2 (BDOrderA.Native.direct_rel p nj hj q a v)
      (BDOrderA.Native.direct_rel p ni hi q a v))) hb
  have f := exact_same (BDOrderA.Native.mean2 (BoundaryFlat.linked (p:=p) hj q a u)
    (BoundaryFlat.linked (p:=p) hi q a u)) hb
  exact ((f.add d).add ((mixed_same p hi hj q a v b).sub (mixed_same p nj hj q a v b))).add
    ((mixed_same p hj hi q a v b).sub (mixed_same p ni hi q a v b))

lemma tensor_same (L R M N : ℝ → ℝ × ℝ → Data) (u : Bool)
    (i : ∀ q a, Same b (fun θ w => L θ w q a) (fun θ w => M θ w q a))
    (j : ∀ q a, Same b (fun θ w => R θ w q a) (fun θ w => N θ w q a)) :
    Same b (fun θ w => tensor (L θ w) (R θ w) u) (fun θ w => tensor (M θ w) (N θ w) u) := by
  cases u <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact ((i _ _).mul ((j _ _).add (j _ _))).add ((i _ _).mul ((j _ _).add (j _ _)))
  · exact (((i _ _).add (i _ _)).mul (j _ _)).add (((i _ _).add (i _ _)).mul (j _ _))

def restored (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  General.combine p K s (fun q a v => side p (K 0) (K 1) q a v θ w)
    (fun q a v => side p (K 2) (K 3) q a v θ w)

lemma restored_same (p : Model) (cfg : LogPlane.legal K) (s : ℝ) (hb : b<0) :
    Same b (restored p K s) (CommonA.raysPair p K s) := by
  let F (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => side p i j q a v θ w)
  let G (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    Split.weighted s p.m (fun a v => CommonA.raySide p i j q a v θ w)
  have t {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q d a : Bool) :
      Same b (fun θ w => F i j q θ w d a) (fun θ w => G i j q θ w d a) := by
    simp only [F,G,Split.weighted,Fintype.sum_bool]
    exact ((side_same p hi hj q a true hb).scale _).add ((side_same p hi hj q a false hb).scale _)
  have y (q : Bool) := tensor_same (F (K 0) (K 1) q) (F (K 2) (K 3) (!q))
    (G (K 0) (K 1) q) (G (K 2) (K 3) (!q)) (flipAt K)
    (t (cfg 0 (by decide)) (cfg 1 (by decide)) q)
    (t (cfg 2 (by decide)) (cfg 3 (by decide)) (!q))
  unfold restored CommonA.raysPair General.combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)

def collapsed (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  exactRays p K s θ w + restored p K s θ w

theorem collapsed_same {d D : ℝ} (hd : 0<d) (cfg : GeneralDiff.Config d D K) (v : Fixed p K s) (hb : b∈Ioo (-1:ℝ) 0) :
    Same b (collapsed p K s) (CommonA.pure p K s) :=
  (exact_same_A hd cfg v hb).add (restored_same p (cfg.legal hd) s hb.2)

end MWZ.SyncedPast
