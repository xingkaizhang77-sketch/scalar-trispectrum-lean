module
public import MWZ.MoveClock
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK QFT.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool)
    (s : ℝ) (u d : Bool)

def cutTime (w : Cutoffs) (t : ℝ) := min w.b (max w.a t)
lemma negative (w : Cutoffs) (t : ℝ) : cutTime w t < 0 :=
  (min_le_left _ _).trans_lt w.hb
lemma inside (w : Cutoffs) (hw : w.a ≤ w.b) (t : ℝ) : cutTime w t ∈ Icc w.a w.b :=
  ⟨le_min hw (le_max_left _ _),min_le_left _ _⟩

def piece (w : Cutoffs) (t : ℝ) :=
  piecewiseSK w p hj q y b (index p.m u) (kernelEntry p s u d) (cutTime w t)
def interior (w : Cutoffs) (t : ℝ) :=
  deltaWeight p.m s u d * pinch (Δ (index p.m u))
    (localEdge w p hj q y b (index p.m u) (cutTime w t))

def bulkOnly (w : Cutoffs) (t : ℝ) :=
  let v := index p.m u
  let D := kernelEntry p s u d
  let x := cutTime w t
  let l := restrictTo w.a x w.ha (negative w t)
  let r := restrictTo x w.b (negative w t) w.hb
  let P := fun z a => Split.contact z p (mag j) q a v
  pinch (Δ v) (coefficient p q y v *
    (D.lesser * P l true - D.greater * P l false + atSign D b * (P r true - P r false)))

def errors (w : Cutoffs) :=
  let v := index p.m u
  let D := kernelEntry p s u d
  let F := fun a => localEdge w p hj q y a v
  pinch (Δ v) (atSign D b * (F true w.b-F false w.b) -
    (D.lesser * F true w.a - D.greater * F false w.a))

theorem switched (w : Cutoffs) (hw : w.a ≤ w.b) (t : ℝ) :
    piece p hj q y b s u d w t - bulkOnly p (j := j) q y b s u d w t -
      interior p hj q y b s u d w t = errors p hj q y b s u d w := by
  rw [piece,ordered_exact w p hj q y b s u d (inside w hw t)]
  simp only [orderedBulk,bulkOnly,interior,errors,pinch]
  ring

theorem ends_zero :
    Reads (errors p hj q y b s u d) 0 := by
  let D := kernelEntry p s u d
  let v := index p.m u
  have hv : v^2=p.m^2 := by cases u <;> simp [v,index]
  have z := (moving_ends p hj q y hv D.lesser D.greater (atSign D b)).scale (-1/(2*Δ v))
  rw [mul_zero] at z
  apply reads_window z
  intro w _
  simp only [errors,pinch,D,v,Pi.smul_apply,smul_eq_mul]
  ring

theorem switched_limit (T : Cutoffs → ℝ) :
    Reads (fun w => piece p hj q y b s u d w (T w) - bulkOnly p (j := j) q y b s u d w (T w) -
      interior p hj q y b s u d w (T w)) 0 :=
  reads_window (ends_zero p hj q y b s u d) (fun w hw => switched p hj q y b s u d w hw (T w))

theorem nonlocal_limit (T : Cutoffs → ℝ) :
    Reads (fun w => piece p hj q y b s u (!u) w (T w) -
      bulkOnly p (j := j) q y b s u (!u) w (T w)) 0 := by
  have h : deltaWeight p.m s u (!u) = 0 := by
    cases u
    · exact (weights_eq p.m s).2.2.1
    · exact (weights_eq p.m s).2.2.2
  simpa only [interior,h,zero_mul,sub_zero] using switched_limit p hj q y b s u (!u) T
end MWZ.Moving
