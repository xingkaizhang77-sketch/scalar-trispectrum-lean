module
public import Clock.Physical
/-! Reader entry point for Section 6. The comparison targets and output brackets
in TeX.* are read from main.tex by sync.py. H n denotes (B.14) at scale n.
All kernels are projected onto the difference frequency. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- (3.8), in units of the prefactor in (3.32), cosine coefficient. -/
def collapsed (α c l m : ℝ) : Reg := fun ε r =>
  let p := hard α c l m (-m)
  let T := inin p p 1 (normSq (BD.late m)) (normSq (BD.late (-m))) ε r
  ↑(8*m/Real.pi)*(T+conj T)

/-- (C.1) with both mixings at the soft end and the shared hard vertex. -/
def squeezed (α c l m : ℝ) : Reg := fun ε r =>
  let p := hard α c l m (-m)
  BD.both α (1-c) l m (-m) ε * (-I) * (p.raw I ε r - p.raw (-I) ε r)

/-- (3.35) after projection, with the other three diagrams in the same basis. -/
def singleSoft (α c l m r t u : ℝ) (H : ℂ) : Reg := fun ε a =>
  let g := BD.both α (1-c) l m (-m) ε
  Bulk.sum (routed α c l m (-m) (g*quartic (l-m) r t u ε a) (g*H))

lemma both_eq (α c l m ε : ℝ) (ha : α ≠ 0) (he : 0 < ε) :
    BD.both α (1-c) l m (-m) ε = c * BD.softSK l m (-m) ε := by
  unfold BD.both BD.dotSK BD.softSK BD.dotBranch BD.branch
  rw [BD.dot_eq α (1-c) l m ha (by simpa [tilt] using he : 0 < (tilt (-I) ε).re),
    BD.dot_eq α (1-c) l m ha (by simpa [tilt] using he : 0 < (tilt I ε).re)]
  push_cast
  ring

/-- Identify the oriented four-graph sum before taking any real readout. -/
lemma graphSum_eval {α c l m r t u : ℝ} (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (G : FourGraphs α c l m r t u) :
    ∀ n : ℝ, 0 < n → Evaluates
      (singleSoft α c (n*l) (n*m) r t u (Bulk.SK.physical l m r t u n))
      (graphSum α c l m r t u n) := by
  let H := Bulk.SK.physical l m r t u
  intro n hn
  rw [graphSum_eq ha G hn,sub_eq_add_neg (n*l)]
  have ev := (BD.projected α (1-c) (n*l) (n*m) (-(n*m)) (H n) r t u ha
    (mul_pos hn (hm.trans hl)) (neg_sq _) (ofReal_ne_zero.mpr hr.ne')
    (ofReal_ne_zero.mpr ht.ne') (ofReal_ne_zero.mpr hu.ne') (by exact_mod_cast hs)).2.1
  obtain ⟨L,hi,hL⟩ := ev
  refine ⟨L,?_,hL⟩
  intro ε he
  have e : singleSoft α c (n*l) (n*m) r t u (H n) ε =
      single α (1-c) l m r t u H n ε := by
    funext a
    unfold singleSoft single trispectrum
    dsimp only
    rw [both_eq _ _ _ _ _ ha he, diagrams_match α c _ _ _ ha (neg_sq _), sub_eq_add_neg (n*l)]
  rw [e]
  exact hi ε he

/-- The limit first takes both regulator limits at each n > 0, then n → ∞.
The single-soft result uses the nondegenerate hard triangle of section 3. -/
theorem clocks (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    Reductions α c ∧ PairLimits α c l m ∧ Individual α c l m ∧
    SoftLines c l m ∧ OrderedLimit α c l m ∧
    leadingValue (fun n => collapsed α c (n*l) (n*m)) (fun _ z => z.re)
      (TeX.collapsed c l m) ∧
    leadingValue (fun n => squeezed α c (n*l) (n*m)) (fun n z => n^4*normSq z)
      (Real.pi^2*l/(16*m*(l^2-m^2)^2) * (TeX.squeezed c l m)^2) ∧
    (∀ r t u : ℝ, 0 < r → 0 < t → 0 < u → r+t+u=1 →
      2*r < 1 → 2*t < 1 → 2*u < 1 →
      let H := Bulk.SK.physical l m r t u
      leadingValue (fun n => singleSoft α c (n*l) (n*m) r t u (H n)) (fun n z => n^2*normSq z)
        (Real.pi^2*l/(m*(l+m)^2) * (TeX.singleSoft c l m r t u)^2)) := by
  have k (x y : ℝ) := hard_match α c x y (-y)
  have co := physical_coefficients α c l m ha hm hl
  refine ⟨reductions α c ha,pair_limits α c l m ha hm hl,co,
    soft_lines c l m hm hl,ordered_limit α c l m ha hm hl,?_,?_,?_⟩
  · rw [show TeX.collapsed c l m = amplitude (1-c) l m ^ 2 by
      unfold TeX.collapsed amplitude;rw [sub_sub_cancel,mul_pow]]
    have e (x y : ℝ) : collapsed α c x y = BD.difference α (1-c) x y := by
      funext ε r;unfold collapsed BD.difference;rw [k]
    simp only [e]
    exact collapse α (1-c) l m ha hm hl
  · rw [show Real.pi^2*l/(16*m*(l^2-m^2)^2)*(TeX.squeezed c l m)^2 =
        (1-(1-c))^2*amplitude (1-c) l m^2*Real.pi^2*l/(16*m*(l^2-m^2)^2) by
        unfold TeX.squeezed amplitude;rw [sub_sub_cancel];ring]
    have e (x y : ℝ) : squeezed α c x y = BD.squeezed α (1-c) x y (-y) := by
      funext ε r;unfold squeezed BD.squeezed;rw [k]
    simp only [e]
    exact squeeze α (1-c) l m ha hm hl
  · intro r t u hr ht hu hs ar at' au H
    have R := co r t u hr ht hu hs ar at' au
    have G := R.2.2.1
    rw [show TeX.singleSoft c l m r t u = total (1-c) l m (shape l m r t u) by
      unfold TeX.singleSoft total shape den;rw [sub_sub_cancel]]
    refine ⟨graphSum α c l m r t u,graphSum_eval ha hm hl hr ht hu hs G,
      measured_total ha hm hl hs ar at' au G R.2.1⟩
end Clock.Paper
