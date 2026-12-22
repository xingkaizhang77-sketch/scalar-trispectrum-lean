module
public import Clock.BDModeBoundary
public import Clock.Future

/-! Positive-frequency Schläfli mode on negative conformal time.
Its differential equation and late coefficients are consequences of
the same integral representation on the real-time Abel boundary. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

def mode (k m : ℝ) : Wave := fun t => Bulk.power (3/2) t * outgoing m (-k*t)
def dmode (k m : ℝ) : Wave := fun t => Bulk.power (3/2) t * factor *
    (3/2*continuation m (edge (-k*t))/t + speed m (edge (-k*t))*(beta*(-k)))

variable {k m t : ℝ}

private lemma coeffs (hk : 0 < k) (hm : m ≠ 0) (ht : t < 0) :
    HasDerivAt (fun t => continuation m (edge (-k*t)))
      (speed m (edge (-k*t))*(beta*(-k))) t ∧
    HasDerivAt (fun t => speed m (edge (-k*t)))
      (acceleration m (edge (-k*t))*(beta*(-k))) t := by
  obtain ⟨a,b⟩ := edge_equation m hm (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht)
  have d := (hasDerivAt_id' t).const_mul (-k)
  constructor
  · apply (a.scomp t d).congr_deriv
    rw [real_smul,ofReal_mul,ofReal_neg,ofReal_one]
    ring
  · apply (b.scomp t d).congr_deriv
    rw [real_smul,ofReal_mul,ofReal_neg,ofReal_one]
    ring

private lemma aux (hk : 0 < k) (ht : t < 0) (m : ℝ) :
    (beta*(-(k:ℂ)))^2*acceleration m (edge (-k*t)) =
      (-((k:ℂ)*t)^2-(m:ℂ)^2)*continuation m (edge (-k*t))/(t:ℂ)^2 -
      speed m (edge (-k*t))*(beta*(-k))/t := by
  have kp := ofReal_ne_zero.mpr hk.ne'
  have tn := ofReal_ne_zero.mpr ht.ne
  generalize e : edge (-k*t) = z
  have ew : z = beta*(-k)*t := by rw [← e]; unfold edge beta; push_cast; ring
  unfold acceleration
  generalize continuation m z = u
  generalize speed m z = v
  rw [ew]
  unfold beta
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

/-- (2.12) for the real-time mode, with both late powers retained. -/
theorem free (hk : 0 < k) (hm : m ≠ 0) : InIn.Free k (Δ m) (mode k m) (dmode k m) := by
  constructor
  · intro x hx
    apply ((Bulk.power_deriv (3/2) x hx).mul ((coeffs hk hm hx).1.const_mul factor)).congr_deriv
    unfold dmode
    ring
  · intro x hx
    have hn := ofReal_ne_zero.mpr hx.ne
    obtain ⟨a,b⟩ := coeffs hk hm hx
    apply (((Bulk.power_deriv (3/2) x hx).mul_const factor).mul
      (((a.const_mul (3/2:ℂ)).div (dreal x) hn).add
        (b.mul_const (beta*(-(k:ℂ)))))).congr_deriv
    have e := aux hk hx m
    have p : Δ m * (3-Δ m) = 9/4+(m:ℂ)^2 := by
      unfold Δ ix
      ring_nf
      simp only [I_sq]
      ring
    simp only [Pi.add_apply,Pi.div_apply,dmode,mode,outgoing,InIn.potential,p]
    field_simp at e ⊢
    linear_combination 16*Bulk.power (3/2) x*factor*e

/-- The remainder in (3.9), after division by the common (-η)^(3/2),
goes to zero on the original real-time contour. -/
theorem late_mode (hk : 0 < k) (m : ℝ) :
    Tendsto (fun t : ℝ => mode k m t / Bulk.power (3/2) t -
      (late m*(↑(-k*t:ℝ):ℂ)^ix m + late (-m)*(↑(-k*t:ℝ):ℂ)^ix (-m))) (𝓝[<] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -k*t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))).const_mul (-k)
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  apply ((late_expansion m).comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : Bulk.power (3/2) t ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))
  simp only [Function.comp_apply,mode,mul_div_cancel_left₀ _ hn]
end Clock.BD.Schlafli
