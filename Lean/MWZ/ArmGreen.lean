module
public import MWZ.ArmPlacement
/-! Green flux of the two powers. The companion branch gives a constant,
even though both homogeneous modes decay individually. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)


def endValue (v z : ℝ) (A B : ℂ) (t : ℝ) :=
  pinch (Δ v) (Clock.flux (Δ v) (Bulk.power (Δ v)) (fun _ => A) (fun _ => 0)
    (fun x => B * Bulk.power (Δ z) x) (fun x => Δ z * B * Bulk.power (Δ z) x / x) t)

theorem diagonal (v : ℝ) (A B : ℂ) (t : ℝ) : endValue v v A B t = 0 := by
  simp only [endValue,Clock.flux,pinch]
  ring

theorem companion (v : ℝ) (A B : ℂ) {t : ℝ} (ht : t<0) :
    endValue v (-v) A B t = (Δ v - Δ (-v))/(2*Δ v)*A*B := by
  have n := ofReal_ne_zero.mpr ht.ne
  have e : Bulk.power (Δ v) t * Bulk.power (Δ (-v)) t = -(t:ℂ)^3 := by
    rw [Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),
      show Δ v + Δ (-v) = (↑(3:ℕ):ℂ) by norm_num [Δ,ix]; ring,cpow_natCast,ofReal_neg]
    ring
  have z : Clock.flux (Δ v) (Bulk.power (Δ v)) (fun _ => A) (fun _ => 0)
      (fun x => B * Bulk.power (Δ (-v)) x) (fun x => Δ (-v) * B * Bulk.power (Δ (-v)) x / x) t =
      -(Δ v - Δ (-v))*A*B := by
    simp only [Clock.flux]
    field_simp
    linear_combination (Δ v-Δ (-v))*A*B*e
  rw [endValue,z,pinch]
  ring

theorem read (k : ℝ) (q : Bool) (v : ℝ) {t : ℝ} (ht : t<0) :
    endValue v v (extNorm k) (homogeneous p k q v) t +
    endValue v (-v) (extNorm k) (homogeneous p k q (-v)) t =
      surface p k q v := by
  rw [diagonal,zero_add,companion _ _ _ ht,surface]

theorem real_integrals {i j : Vec} (hj : 0<mag j) (e : mag i=mag j) (z : i+j=0)
    (hl : 0<p.l) (q u : Bool) :
    Join.First (fun W => Join.packet p u (Common.actual p i j q W))
      (Join.packet p u (out p j q) - insertion p (mag j) q true (index p.m u) /
      (2*(index p.m u:ℂ))) := by
  rw [← earlier]
  exact Join.weighted p q u hj e z hl

end MWZ.Arm
