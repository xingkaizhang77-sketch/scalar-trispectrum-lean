module
public import MWZ.ExchangeAbelRecurrence
public import MWZ.ExchangeAbelSource
/-! Closure of the source bounds under linear combination and
under transferring a Mellin weight between test and source. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum
variable {F G : ℝ → Wave} {z v : ℂ}

lemma Forcing.rephase (h : Forcing z F)
    (eq : ∀ q, 0<q → ∀ t, t<0 →
      Bulk.power v t * G q t = Bulk.power z t * F q t) : Forcing v G := by
  have m (n : ℕ) (q : ℝ) (hq : 0<q) (w : ℂ) :
      entry n z w (F q) =ᵐ[volume.restrict (Iic (-1))] entry n v w (G q) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [entry,pw]
    rw [mul_right_comm _ (exp _),mul_assoc _ (Bulk.power _ _),
      mul_right_comm ((t:ℂ)^n * Bulk.power v t) (exp _),mul_assoc _ (Bulk.power v t),
      eq q hq t (neg ht)]
  refine ⟨fun n q w hq hw => (h.int n q w hq hw).congr (m n q hq w),h.one.congr' ?_,
    fun n K a hK d ha => (h.waves n K a hK d ha).congr ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq using integral_congr_ae (m 0 q hq 1)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact .of_forall fun _ => integral_congr_ae (m n q hq _)

lemma Forcing.scale (h : Forcing z F) (a : ℂ) :
    Forcing z (fun q t => a * F q t) := by
  have m (n : ℕ) (q : ℝ) (w : ℂ) :
      entry n z w (fun t => a * F q t) = fun t => a * entry n z w (F q) t := by
    funext t
    unfold entry
    ring
  have j (n : ℕ) (q : ℝ) (w : ℂ) :
      moment n z w (fun t => a * F q t) = a * moment n z w (F q) := by
    rw [moment,m,integral_const_mul];rfl
  constructor
  · intro n q w hq hw
    rw [m]
    exact (h.int n q w hq hw).const_mul a
  · simp only [j]
    simpa only [mul_zero] using h.one.const_mul a
  intro n K v hK d hv
  simp only [j]
  simpa only [mul_zero] using (const a).mul (h.waves n K v hK d hv)

lemma Forcing.plus (h : Forcing z F) (g : Forcing z G) :
    Forcing z (fun q t => F q t + G q t) := by
  have m (n : ℕ) (q : ℝ) (w : ℂ) :
      entry n z w (fun t => F q t + G q t) =
        fun t => entry n z w (F q) t + entry n z w (G q) t := by
    funext t
    unfold entry
    ring
  have j (n : ℕ) (q : ℝ) (w : ℂ) (hq : 0<q) (hw : 0<w.re) :
      moment n z w (F q) + moment n z w (G q) = moment n z w (fun t => F q t + G q t) := by
    rw [moment,moment,moment,m,integral_add (h.int n q w hq hw) (g.int n q w hq hw)]
  constructor
  · intro n q w hq hw
    rw [m]
    exact (h.int n q w hq hw).add (g.int n q w hq hw)
  · have i := h.one.add g.one
    rw [add_zero] at i
    apply i.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq using j 0 q 1 hq one_pos
  intro n K v hK d hv
  have i := (h.waves n K v hK d hv).add (g.waves n K v hK d hv)
  rw [add_zero] at i
  apply i.congr
  filter_upwards [self_mem_nhdsWithin] with q hq
  filter_upwards [self_mem_nhdsWithin] with e he using j n q _ hq (freq_pos hK q he)

lemma light_bound (σ : ℂ) (hσ : σ^2=1) : Forcing 0 (lightSource σ) :=
  ⟨fun n _ _ hq hw => (light_growth σ hσ hq).integrable n _ hw,lightSource_anchor σ hσ,
    fun n _ _ hK d hv => lightSource_reads n σ hσ hK d hv⟩

lemma square_bound (σ : ℂ) (hi : σ.im=0) : Forcing 0 (squareSource σ) :=
  ⟨fun n _ _ hq hw => (square_growth σ hi hq).integrable n _ hw,squareSource_anchor σ hi,
    fun n _ _ hK d hv => squareSource_reads n σ hi hK d hv⟩
end MWZ.ExchangeAbel
