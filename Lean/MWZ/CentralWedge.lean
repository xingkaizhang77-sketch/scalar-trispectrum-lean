module
public import MWZ.OrderResult
/-! Both endpoint operations in a single time-ordered triangle. No limit,
factorization, or cancellation between different trees is used here. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window

structure Arm where
  raw : Wave
  bulk : Wave
  edge : Wave
  cr : Reg raw
  cb : Reg bulk
  green : ∀ {x y : ℝ}, x < 0 → y < 0 →
    (∫ t in x..y, raw t) = (∫ t in x..y, bulk t) + (edge y - edge x)

def upper (w : Cutoffs) (f : Wave) (t : ℝ) := ∫ x in t..w.b, f x
def total (w : Cutoffs) (f : Wave) := ∫ x in w.a..w.b, f x
def triangle (w : Cutoffs) (f g : Wave) := total w fun t => g t * upper w f t
def coincident (w : Cutoffs) (A B : Arm) :=
  total w (fun t => B.edge t * A.bulk t - B.raw t * A.edge t)
def exterior (w : Cutoffs) (A B : Arm) :=
  A.edge w.b * total w B.raw - B.edge w.a * total w A.bulk

variable (w : Cutoffs) {f g : Wave} (A B : Arm)

lemma integrable (hf : Reg f) : IntervalIntegrable f volume w.a w.b :=
  (hf.mono (InIn.negInterval w.ha w.hb)).intervalIntegrable

lemma upper_deriv (hf : Reg f) {t : ℝ} (ht : t < 0) :
    HasDerivAt (upper w f) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left
    (hf.mono (InIn.negInterval ht w.hb)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Iio t ht) (hf.continuousAt (Iio_mem_nhds ht))

lemma upper_reg (hf : Reg f) : Reg (upper w f) :=
  fun _ ht => (upper_deriv w hf ht).continuousAt.continuousWithinAt

lemma Arm.derivative {t : ℝ} (ht : t < 0) :
    HasDerivAt A.edge (A.raw t - A.bulk t) t := by
  let d : Cutoffs := ⟨t,t,ht,ht⟩
  have h := ((upper_deriv d A.cb ht).sub (upper_deriv d A.cr ht)).add_const (A.edge t)
  apply (h.congr_of_eventuallyEq _).congr_deriv
  · ring
  · filter_upwards [Iio_mem_nhds ht] with x hx
    simp only [Pi.sub_apply, upper, d, A.green hx ht]
    ring

lemma Arm.ce : Reg A.edge :=
  fun _ ht => (A.derivative ht).continuousAt.continuousWithinAt

lemma cmul (hf : Reg f) (hg : Reg g) : Reg (fun t => f t * g t) := hf.mul hg
lemma total_sub (hf : Reg f) (hg : Reg g) :
    total w (fun t => f t - g t) = total w f - total w g :=
  intervalIntegral.integral_sub (integrable w hf) (integrable w hg)

lemma lower_reduce (hf : Reg f) :
    triangle w f B.raw - triangle w f B.bulk =
      total w (fun t => B.edge t * f t) - B.edge w.a * total w f := by
  have neg := InIn.negInterval w.ha w.hb
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := B.edge) (v := upper w f) (u' := fun t => B.raw t - B.bulk t) (v' := fun t => -f t)
    (fun _ hx => B.derivative (neg hx)) (fun _ hx => upper_deriv w hf (neg hx))
    (integrable w (B.cr.sub B.cb)) (integrable w hf.neg)
  simp only [mul_neg,intervalIntegral.integral_neg,sub_mul,
    intervalIntegral.integral_sub (integrable w (cmul B.cr (upper_reg w hf)))
      (integrable w (cmul B.cb (upper_reg w hf))),
    show upper w f w.b = 0 by simp [upper]] at h
  unfold triangle total
  unfold upper at *
  linear_combination h

lemma upper_reduce (hg : Reg g) :
    triangle w A.raw g - triangle w A.bulk g =
      A.edge w.b * total w g - total w (fun t => g t * A.edge t) := by
  unfold triangle
  rw [← total_sub w (cmul hg (upper_reg w A.cr)) (cmul hg (upper_reg w A.cb))]
  rw [show A.edge w.b * total w g = total w (fun t => A.edge w.b * g t)
      from (intervalIntegral.integral_const_mul _ g).symm,
    ← total_sub w (cmul (f := fun _ => A.edge w.b) continuousOn_const hg) (cmul hg A.ce)]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only [upper]
  rw [A.green (InIn.negInterval w.ha w.hb ht) w.hb]
  ring

theorem split :
    triangle w A.raw B.raw =
    triangle w A.bulk B.bulk + coincident w A B + exterior w A B := by
  unfold coincident exterior
  rw [total_sub w (cmul B.ce A.cb) (cmul B.cr A.ce)]
  linear_combination upper_reduce w A B.cr + lower_reduce w B A.cb

/-- Reducing the other end first gives exactly the same equal-time and
outer-boundary sum, including products of the two fluxes. -/
theorem reverse :
    coincident w A B + exterior w A B =
      total w (fun t => B.edge t * A.raw t - B.bulk t * A.edge t) +
        (A.edge w.b * total w B.bulk - B.edge w.a * total w A.raw) := by
  rw [total_sub w (cmul B.ce A.cr) (cmul B.cb A.ce)]
  linear_combination lower_reduce w B A.cr + upper_reduce w A B.cb - split w A B
end MWZ.Central
