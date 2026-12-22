module
public import Clock.MeasuredEquation
public import Clock.HardStabilityResponse

/-! (B.14) with all three momentum routings. The propagator and both
cutoffs are specified by the integral. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

/-- One mixed line. Positive momentum and nonzero mass parameter are the
physical domain. Values elsewhere do not enter any regulator limit. -/
def mixedLine (l m p q r : ℝ) : InIn.Reg :=
  if h : 0 < r ∧ m ≠ 0 then
    observation (integral l p q (BD.Schlafli.vacuum h.1 (neg_ne_zero.mpr h.2)).kernel)
  else fun _ _ => 0

def abel (F : InIn.Reg) : ℂ :=
  limUnder (𝓝[>] 0) (fun e => limUnder (𝓝[>] 0) (F e))

lemma abel_eq {F : InIn.Reg} {z : ℂ} (h : Evaluates F z) : abel F = z := by
  obtain ⟨f,k,g⟩ := h
  exact (g.congr' (by
    filter_upwards [self_mem_nhdsWithin] with e he using (k e he).limUnder_eq.symm :
    ∀ᶠ e in 𝓝[>] 0, f e = limUnder (𝓝[>] 0) (F e))).limUnder_eq

def triangleLine (l m r t u : ℝ) : InIn.Reg := fun e a =>
  mixedLine l m t u r e a + mixedLine l m u r t e a + mixedLine l m r t u e a

def physical (l m r t u : ℝ) : Wave := fun n => abel (triangleLine (n*l) (n*m) r t u)

def Result (l m p q r : ℝ) : Prop :=
  let Y := fun n => abel (mixedLine (n*l) (n*m) p q r)
  (∀ n : ℝ, 0 < n → Evaluates (mixedLine (n*l) (n*m) p q r) (Y n)) ∧
  Tendsto (fun n : ℝ => n*(Y n/Q (n*l-n*m) r p q)) atTop
    (𝓝 (-2*I*(-↑((1-r)/den l m r))))

theorem combine {l m r t u : ℝ} (hm : 0 < m) (hl : m < l)
    (ar : 2*r ≤ 1) (at' : 2*t ≤ 1) (au : 2*u ≤ 1)
    (R : Result l m t u r) (T : Result l m u r t) (U : Result l m r t u) :
    (∀ n : ℝ, 0 < n → Evaluates (triangleLine (n*l) (n*m) r t u) (physical l m r t u n)) ∧
    Tendsto (fun n : ℝ => n*(physical l m r t u n/Q (n*l-n*m) r t u)) atTop
      (𝓝 (2*ix (response l m r t u))) := by
  have h (n : ℝ) (hn : 0 < n) := ((R.1 n hn).add (T.1 n hn)).add (U.1 n hn)
  constructor
  · intro n hn
    have e := abel_eq (h n hn)
    change physical l m r t u n = _ at e
    rw [e]
    exact h n hn
  rw [(responses l m r t u hl hm ar at' au).1]
  have k := (R.2.add T.2).add U.2
  rw [show -2*I*(-↑((1-r)/den l m r)) + -2*I*(-↑((1-t)/den l m t)) +
        -2*I*(-↑((1-u)/den l m u)) = 2*ix (B l m r t u) by
          unfold B tri ix; push_cast; ring] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e := abel_eq (h n hn)
  change physical l m r t u n = _ at e
  have v (w : ℝ) : Q w t u r = Q w r t u := by unfold Q; ring
  have w (z : ℝ) : Q z u r t = Q z r t u := by unfold Q; ring
  rw [e,v,w]
  ring

theorem from_surfaces {l m p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ht : 2*r < 1) (hm : 0 < m) (hl : m < l)
    (boundary : ∀ n : ℝ, 0 < n → ∀ V : Vacuum r (-(n*m)), Boundary (n*l) p q V.kernel) :
    Result l m p q r := by
  have contact (n : ℝ) (K : Kernel r (Δ (-(n*m)))) :
      Stable r (p+q) (fun e a x => observation (energyContact (n*l) p q K x) e a)
        (sourceAt (n*(l-m)) p q r) := by
    obtain ⟨J,c,d⟩ := uniform_energy_source (n*l) p q K hp hq hr
    refine ⟨J,c,d.congr_right ?_⟩
    intro x _
    simp only [sourceAt,pref,Energy.A,← sub_eq_add_neg,← mul_sub,ofReal_div,
      ofReal_add,ofReal_mul,ofReal_pow]
  let V := fun (n : ℝ) (hn : 0 < n) =>
    BD.Schlafli.vacuum hr (neg_ne_zero.mpr (mul_pos hn hm).ne')
  let F := fun (j : ℕ) (n : ℝ) => if hn : 0 < n then field (n*l) p q (V n hn).kernel j
    else (0 : ℝ → ℝ → Wave)
  obtain ⟨X,Z,h,k⟩ := stable_response hp hq hr hs ht hm hl (F 2) (F 3)
    (fun n hn => by
      simp only [F,dite_eq_left hn]
      exact stable_ode (V n hn).kernel hp hq hr (contact n _) (boundary n hn (V n hn)))
    (fun n hn e a _ ha hs x _ => by
      simp only [F,dite_eq_left hn]
      exact observation_deriv _ _ _ _ 2 e a x ha hs)
  have v (n : ℝ) (hn : 0 < n) : Evaluates (mixedLine (n*l) (n*m) p q r)
      (-2*I*responseY p q (X n) (Z n)) := by
    obtain ⟨b,d⟩ := h n hn
    simp only [F,dite_eq_left hn] at b d
    rw [mixedLine,dite_eq_left ⟨hr,(mul_pos hn hm).ne'⟩]
    exact (read_leg (n*l) p q (V n hn).kernel b d).2
  constructor
  · intro n hn
    dsimp only
    rw [abel_eq (v n hn)]
    exact v n hn
  · apply (k.const_mul (-2*I)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [abel_eq (v n hn)]
    ring

end Clock.Bulk.SK
