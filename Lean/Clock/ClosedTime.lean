module
public import Clock.ModeEnergy
/-! Closed-time-path contraction at a finite upper endpoint.
The signs of the opposite-branch terms follow from the reversed
orientation of the return integral. -/
open Complex Set MeasureTheory Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

def BoundedSource (a : ℝ) (F : Wave) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, a ≤ t → t < 0 → ‖F t‖ ≤ K

private lemma weight_bound {b t : ℝ} (ht : t ≤ b) (hb : b < 0) :
    Real.sqrt ((-b)^3) * Real.sqrt ((-t)^3) ≤ (-b)*t^2 := by
  have h := ht.trans_lt hb
  have pb := neg_pos.mpr hb
  have pt := neg_pos.mpr h
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have w := mul_le_mul_of_nonneg_left (neg_le_neg ht)
    (show 0 ≤ (-b)^2*(-t)^3 by positivity)
  linarith

/-- An ordered contraction at the turning point. The growing primitive
is multiplied by the outgoing decaying mode before taking the limit. -/
def turn (a : ℝ) (u v F : Wave) (b : ℝ) :=
  u b * (∫ x in a..b, density v F x)

theorem turn_bound {a : ℝ} {u v F : Wave}
    (hu : Controlled a u) (hv : Controlled a v) (hf : BoundedSource a F) :
    BoundedSource a (turn a u v F) := by
  obtain ⟨A,hA,hu⟩ := hu
  obtain ⟨B,hB,hv⟩ := hv
  obtain ⟨C,hC,hf⟩ := hf
  let K := A*B*C
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro b ha hb
  have pb := neg_pos.mpr hb
  let g : ℝ → ℝ := fun t => K*(-b)/t^2
  have hg : IntervalIntegrable g volume a b :=
    (show ContinuousOn g (uIcc a b) from continuousOn_const.div
      (continuousOn_id.pow 2) fun x hx => pow_ne_zero 2 (mem_Iio.mp (negInterval
        (ha.trans_lt hb) hb hx)).ne).intervalIntegrable
  unfold turn
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le ha (.of_forall ?_) hg).trans ?_
  · intro t ht
    have h := ht.2.trans_lt hb
    have nt := h.ne
    unfold density g
    rw [norm_mul,norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg h,
      ← mul_div_assoc]
    have w := mul_le_mul (hu b ha hb) (mul_le_mul (hv t ht.1.le h) (hf t ht.1.le h)
      (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    apply (div_le_div_of_nonneg_right w (by positivity : 0 ≤ (-t)^4)).trans
    rw [show (-t)^4 = t^2*t^2 by ring,← div_div, div_le_div_iff_of_pos_right (sq_pos_of_ne_zero nt), div_le_iff₀ (sq_pos_of_ne_zero nt)]

    unfold K
    have e := mul_le_mul_of_nonneg_left (weight_bound ht.2 hb) hK
    unfold K at e
    linarith
  · have e : (∫ t in a..b, g t) = K*b/b - K*b/a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => K*b/t) _ hg
      intro t ht
      have nt := (mem_Iio.mp (negInterval (ha.trans_lt hb) hb ht)).ne
      apply ((hasDerivAt_const t (K*b)).div (hasDerivAt_id' t) nt).congr_deriv
      unfold g
      ring
    rw [e,mul_div_cancel_right₀ _ hb.ne]
    exact sub_le_self _ (div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hK hb.le)
      (ha.trans_lt hb).le)

lemma BoundedSource.sub {a : ℝ} {u v : Wave} (hu : BoundedSource a u)
    (hv : BoundedSource a v) : BoundedSource a (u-v) := by
  obtain ⟨A,hA,f⟩ := hu
  obtain ⟨B,hB,g⟩ := hv
  exact ⟨A+B,add_nonneg hA hB, fun t ha ht =>
    (norm_sub_le _ _).trans (add_le_add (f t ha ht) (g t ha ht))⟩

variable {k z t : ℂ} (w : Window z t) (L : Kernel k z) (F G : Wave)

/-- The two ordered kernels, including the two off-diagonal Wightman
integrals. On the return branch interchange modes and restore the
Wronskian by a minus sign. -/
def forward : Kernel k z :=
  { L with A := 0, B := -(∫ x in w.a..w.b, density L.u G x) }

def backward : Kernel k z where
  u := fun x => -L.v x
  du := fun x => -L.dv x
  v := L.u
  dv := L.du
  hu := by
    refine ⟨fun x hx => (L.hv.d x hx).neg,?_⟩
    intro x hx
    apply (L.hv.dd x hx).neg.congr_deriv
    ring
  hv := L.hu
  wr x hx := by rw [← L.wr x hx]; ring
  A := 0
  B := ∫ x in w.a..w.b, density L.v F x

def junction (a : ℝ) (u v : Wave) : Wave := turn a u L.v F - turn a v L.u G

theorem glue (hf : Reg F) (hg : Reg G) :
    let p := w.solve (forward w L G) F hf
    let q := w.solve (backward w L F) G hg
    p.f w.b = junction L F G w.a L.u L.v w.b ∧
    q.f w.b = p.f w.b ∧ p.v w.b = junction L F G w.a L.du L.dv w.b ∧
    q.v w.b = p.v w.b := by
  simp only [forward,backward,Window.solve,left,right,combine,junction,turn,Pi.sub_apply,
    intervalIntegral.integral_same,zero_add,add_zero]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Clock.Bulk
