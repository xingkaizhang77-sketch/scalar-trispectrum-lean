module
public import MWZ.PastMeasure
/-! Resolve the actual signed mixed arm at ordered times. The earlier
SK sign fixes both heavy modes. Only the later light vertex is summed. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Spectrum
variable (p : Model) (k l : Vec) (q y : Bool) (v : ℝ)

def massive (a : Bool) (r m t : ℝ) :=
  if a then conj (mode r m (-t)) else mode r m (-t)
def vertex (b : Bool) (t : ℝ) (a : Bool) := if b then
    mid p k (-t) a * Bulk.power (Δ v) (-t)
  else Window.Late.mix p q y l (-t) a

def first (b a : Bool) (t : ℝ) :=
  jac t * vertex p k l q y v b t a * massive a (mag l) p.m t
def second (b a : Bool) (t : ℝ) :=
  jac t * (∑ r, vertex p k l q y v b t r) * massive (!a) (mag l) p.m t

lemma arm_eq (b : Bool) {t z : ℝ} (ht : z<t) :
    jac t * jac z * Tilt.signedEnd v (Split.mixed p k l q y) 0 (pair b t z) =
      ∑ a, first p k l q y v b a t * second p k l q y v (!b) a z := by
  have d {x w : ℝ} (h : x<w) (a c : Bool) :
      rline (mode (mag l) p.m) (-w) (-x) a c =
        massive a (mag l) p.m w * massive (!a) (mag l) p.m x := by
    unfold rline
    rw [heavy_eq]
    cases a <;> cases c <;> simp [propagator,massive,not_lt.mpr h.le]
  have u {x w : ℝ} (h : x<w) (a c : Bool) :
      rline (mode (mag l) p.m) (-x) (-w) c a =
        massive a (mag l) p.m w * massive (!a) (mag l) p.m x := by
    unfold rline
    rw [heavy_eq]
    cases a <;> cases c <;> simp [propagator,massive,h,mul_comm]
  have h (a c : Bool) (r : Times 2) :
      Window.prop p l ![a,c] r 0 1 = rline (mode (mag l) p.m) (r 0) (r 1) a c := rfl
  rw [Tilt.signedEnd,split2]
  cases b
  · simp only [Fintype.sum_bool,Split.mixed,first,second,vertex,pair,h,mid,Window.Late.mix,
      Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,u ht]
    ring
  · simp only [Fintype.sum_bool,Split.mixed,first,second,vertex,pair,h,mid,Window.Late.mix,
      Bool.not_true,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,d ht]
    ring

lemma gap_eq (b : Bool) {t z : ℝ} (hz : 0<z) (ht : z<t) (e : ℝ) :
    gap e (pair b t z) = D e z t 0 := by
  have u := hz.trans ht
  have h : ‖pair b t z‖ = t := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg u.le]
      intro i
      cases b <;> fin_cases i <;> simp [pair,Real.norm_of_nonneg hz.le,Real.norm_of_nonneg u.le,ht.le]
    · have j := norm_le_pi_norm (pair b t z) (if b then 0 else 1)
      cases b <;> simpa [pair,Real.norm_of_nonneg u.le] using j
  rw [gap,h]
  cases b <;> simp [D,part,simple,Tilt.switch,Tilt.length,Fin.sum_univ_two,pair,
    abs_of_pos hz,abs_of_pos u] <;> ring_nf

theorem pair_eq (b : Bool) {t z : ℝ} (hz : 0<z) (ht : z<t) (e : ℝ) :
    jac t * jac z * mixedTest p k l q y v e (pair b t z) =
      ∑ a, D e z t 0 * first p k l q y v b a t * second p k l q y v (!b) a z := by
  rw [mixedTest,gap_eq b hz ht,mul_left_comm,arm_eq p k l q y v b ht,Finset.mul_sum]
  simp only [mul_assoc]
end MWZ.Past
