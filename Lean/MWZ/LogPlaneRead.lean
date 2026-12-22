module
public import MWZ.LogPlaneSample
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! All finite windows, including degenerate intervals, and the six physical samples. The contours may depend on the regulator and on each sampled momentum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window MWZ.Probe MWZ.Moving
variable {w : Cutoffs} (g G : Path w) (p : Model) (k : Mom) {s : ℝ} (e δ : ℝ)
lemma void {n : ℕ} (i : Fin n) (h : w.b < w.a) (F R : Times n → ℂ) :
    (∫ t, F t ∂Window.base (window w) n) = ∫ t, R t ∂Window.base (window w) n := by
  apply integral_congr_ae
  filter_upwards [box_mem (n := n) w] with t ht
  have a := ht i (mem_univ _)
  exact ((not_le.mpr h) (a.1.trans a.2)).elim

theorem finite (he : sameEnds g (straight w)) (hs : 0 < s) (hk : legal k) :
    channel g p k s e δ collapsed = Sample.channel p k (BD.Schlafli.mode s p.m) e δ collapsed w := by
  rw [← straight_sample w p e δ hs hk]
  rcases le_or_gt w.a w.b with h|h
  · exact deform_channel g p k s e δ h _ he _
  unfold channel
  congr 1
  apply List.map_congr_left
  intro i _
  cases i.d with
  | a x y => exact Finset.sum_congr rfl fun _ _ => void (0 : Fin 2) h _ _
  | b x y => exact Finset.sum_congr rfl fun _ _ => void (0 : Fin 3) h _ _
  | c x y z =>
    cases z
    · exact Finset.sum_congr rfl fun _ _ => void (0 : Fin 4) h _ _
    · rfl
  | _ => rfl

structure Family where
  run : (w : Cutoffs) → Mom → ℝ → ℝ → ℝ → Path w
  fixed : ∀ w K s e δ, sameEnds (run w K s e δ) (straight w)

lemma geometry (k r : ℝ) (hs : 0<s) : legal (Geometry.quad k r s) := by
  intro n hn
  apply Real.sqrt_pos_of_pos
  interval_cases n <;>
    simp [Geometry.quad,Link.mom,scalar,Fin.sum_univ_succ,Geometry.left,Geometry.right,← sq,neg_div] <;>
    positivity

variable (H : Family) (u v : ℝ)
def read (w : Cutoffs) (s : ℝ) :=
  samples p.m s fun t =>
    let K := Geometry.quad u v t
    channel (H.run w K t e δ) p K t e δ collapsed

lemma read_eq (hs : 0 < s) :
    read p e δ H u v w s = Sample.read w p e δ (Geometry.quad u v) s := by
  have h (t : ℝ) (ht : 0<t) := finite _ p _ e δ (H.fixed w (Geometry.quad u v t) t e δ) ht (geometry u v ht)
  have a : 0 < period p.m s := shift_pos _ (shift_pos _ hs)
  have b : 0 < period p.m (period p.m s) := shift_pos _ (shift_pos _ a)
  simp only [read,Sample.read,samples,h _ hs,h _ a,h _ b]

def portion (w : Cutoffs) (s : ℝ) (b : Bool) :=
  (read p e δ H u v w s + (if b then -1 else 1) * read p e δ H u v w (shift p.m s)) / 2
lemma portion_eq (hs : 0 < s) (b : Bool) :
    portion p e δ H u v w s b = Sample.channelPart w p e δ (Geometry.quad u v) s b := by
  rw [portion,read_eq p e δ H u v hs,read_eq p e δ H u v (shift_pos _ hs),Sample.channelPart]
end MWZ.LogPlane
