module
public import Clock.Wightman
public import Clock.Manuscript
public import Clock.Derivative
public import Clock.Amplitudes
public import Clock.MomentBounds
/-! Connect regulated integrals to leading observations without assuming
any evaluated Gamma product. Q in the hard-response condition is itself
specified by the integral. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

def leadingValue (F : ℝ → Reg) (readout : ℝ → ℂ → ℝ) (v : ℝ) : Prop :=
  ∃ A : Wave, (∀ n : ℝ, 0 < n → Evaluates (F n) (A n)) ∧
    Tendsto (fun n => readout n (A n)) atTop (𝓝 v)

/-- Each routing uses the same linear extraction for all its moments.
The normalization is the quartic integral. The mixed slopes are outputs. -/
def saddle (l m r t u : ℝ) (H : Wave) : Prop :=
  let V : Wave := fun n => Q (n*l-n*m) r t u
  ∃ (R : Bulk.Family l m t u r) (T : Bulk.Family l m u r t) (U : Bulk.Family l m r t u),
    Bulk.TwoMoments R V ∧ Bulk.TwoMoments T V ∧ Bulk.TwoMoments U V ∧
    ∀ n : ℝ, 0 < n → H n = -2*I*(Bulk.slopeValue R n+Bulk.slopeValue T n+Bulk.slopeValue U n)

lemma unique {F : Reg} {a b : ℂ} (h : Evaluates F a) (k : Evaluates F b) : a = b := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  apply tendsto_nhds_unique h
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact tendsto_nhds_unique (hB ε hε) (hA ε hε)

lemma quartic_eval (w : ℝ) (r t u : ℂ) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hs : r+t+u = 1) : Evaluates (quartic w r t u) (Q w r t u) := by
  have e := (InIn.cubic w r t u hs hr ht hu).map (fun x => x/(r*t*u)) (by fun_prop)
  simp only [mul_div_cancel_left₀ _ (by simp [hr,ht,hu] : r*t*u ≠ 0)] at e
  exact e

/-- The coefficient of the mixed integral is solved from the tested
equation. Its shape is then compared with the sum printed in (3.45). -/
lemma responseLaw (l m r t u : ℝ) (H : Wave) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1) (h : saddle l m r t u H) :
    Tendsto (fun n : ℝ => n*(H n/Q (n*l-n*m) r t u)) atTop
      (𝓝 (2*ix (response l m r t u))) ∧
    response l m r t u = TeX.response l m r t u := by
  let W : Wave := fun n => Q (n*l-n*m) r t u
  obtain ⟨R,T,U,hR,hT,hU,hH⟩ := h
  have hw : ∀ᶠ n in atTop, W n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0,(BD.q_limit _ (sub_pos.mpr hl) r t u).eventually
      (lt_mem_nhds (by positivity : 0 < 2*Real.pi*(l-m)^2))] with n hn he
    unfold W
    intro e
    simp [mul_sub,e] at he
  have hR := (Bulk.two_iff R W ht hu (by linarith) ar hm hl hw).mp hR
  have hT := (Bulk.two_iff T W hu hr (by linarith) at' hm hl hw).mp hT
  have hU := (Bulk.two_iff U W hr ht hs au hm hl hw).mp hU
  have k := (((Bulk.localized R W hR (by linarith) ar hm hl hw).add
    (Bulk.localized T W hT (by linarith) at' hm hl hw)).add
    (Bulk.localized U W hU hs au hm hl hw)).const_mul (-2*I)
  rw [(responses l m r t u hl hm ar at' au).1]
  refine ⟨?_,rfl⟩
  have a : -2*I*(-↑((1-r)/den l m r) + -↑((1-t)/den l m t) + -↑((1-u)/den l m u)) =
      2*ix (B l m r t u) := by
    unfold B tri ix
    push_cast
    ring
  rw [a] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold W
  rw [hH n hn]
  ring

lemma collapse (α d l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    leadingValue (fun n => BD.difference α d (n*l) (n*m)) (fun _ z => z.re)
      (amplitude d l m ^ 2) := by
  refine ⟨fun n => ↑(cosineCoeff d (n*l) (n*m)),
    fun n hn => BD.difference_eval _ _ _ _ ha (mul_pos hn hm),?_⟩
  simpa using (largeMass d l m hm hl).1

lemma squeeze (α d l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    leadingValue (fun n => BD.squeezed α d (n*l) (n*m) (-(n*m)))
      (fun n z => n^4*normSq z)
      ((1-d)^2*amplitude d l m^2*Real.pi^2*l/(16*m*(l^2-m^2)^2)) := by
  refine ⟨fun n => BD.three d (n*l) (n*m),?_,BD.three_limit d l m hm hl⟩
  intro n hn
  have h := BD.squeezed_eval α d (n*l) (n*m) (-(n*m)) ha (mul_pos hn (hm.trans hl)) (neg_sq _)
  simpa only [BD.three,sub_eq_add_neg] using h

def single (α d l m r t u : ℝ) (H : Wave) (n : ℝ) : Reg := fun ε =>
  trispectrum α d (n*l) (n*m) (-(n*m)) (BD.softSK (n*l) (n*m) (-(n*m)) ε) (H n) r t u ε

def Response (l m r t u : ℝ) (H : Wave) : Prop :=
  Tendsto (fun n : ℝ => n*(H n/Q (n*l-n*m) r t u)) atTop
    (𝓝 (2*ix (response l m r t u)))

lemma soft_limit (d l m r t u : ℝ) (H : Wave) (hm : 0 < m) (hl : m < l)
    (hs : r+t+u=1)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1)
    (law : d=1 ∨ d=0 ∨ Response l m r t u H) :
    Tendsto (fun n : ℝ => n^2*normSq (softResult d (ix (n*l)) (Δ (-(n*m)))
      (BD.g (n*l) (n*m) (-(n*m))) (Q (n*l-n*m) r t u) (H n)))
      atTop (𝓝 (Real.pi^2*l/(m*(l+m)^2)*total d l m (shape l m r t u)^2)) := by
  rcases law with h|h|k
  · subst d
    simp [softResult,total]
  · subst d
    simpa [softResult,total,BD.four] using BD.four_limit l m hm hl r t u
  · apply BD.response_limit d l m r t u hl hm hs ar at' au
    exact k

lemma single_soft (α d l m r t u : ℝ) (H : Wave) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1)
    (law : d=1 ∨ d=0 ∨ Response l m r t u H) :
    leadingValue (single α d l m r t u H) (fun n z => n^2*normSq z)
      (Real.pi^2*l/(m*(l+m)^2)*total d l m (shape l m r t u)^2) := by
  refine ⟨_,?_,soft_limit d l m r t u H hm hl hs ar at' au law⟩
  intro n hn
  have h := (BD.projected α d (n*l) (n*m) (-(n*m)) (H n) r t u ha
    (mul_pos hn (hm.trans hl)) (neg_sq _) (ofReal_ne_zero.mpr hr.ne')
    (ofReal_ne_zero.mpr ht.ne') (ofReal_ne_zero.mpr hu.ne') (by exact_mod_cast hs)).2.1
  unfold single
  rw [sub_eq_add_neg (n*l)]
  exact h
end Clock.Paper
