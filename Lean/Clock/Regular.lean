module
public import Clock.Reading
public import Clock.HardTailFuture
public import Clock.HardTailODE

/-! Continuity of the regulated SK samples in the lower endpoint.
The moving time and the integration variable are capped at the fixed
negative upper endpoint, so the kernels extend continuously to ℝ². -/
open Complex MeasureTheory Set
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

/-- Move the lower endpoint, keeping both arguments in the negative half-line. -/
def probe (b : ℝ) (hb : b < 0) (x : ℝ) : Cutoffs :=
  ⟨min x b,b,(min_le_right x b).trans_lt hb,hb⟩

private lemma of_continuous {F : Cutoffs → ℂ}
    (h : ∀ b hb, Continuous (fun x => F (probe b hb x))) : Regular F := by
  intro e a _ ha hs
  have c : ContinuousOn (sampleAt F a) (uIcc a a⁻¹) := by
    apply ((h (-a) (neg_lt_zero.mpr ha)).comp continuous_neg).continuousOn.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩]
    have hat : a ≤ t := by
      rw [uIcc_of_le (hs.trans ((one_lt_inv₀ ha).mpr hs)).le] at ht
      exact ht.1
    simp only [Function.comp_apply,probe,min_eq_left (neg_le_neg hat)]
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable

private lemma over {b : ℝ} (f : ℝ → Wave)
    (h : Continuous (fun p : ℝ × ℝ => f p.1 (min p.2 b))) :
    Continuous (fun x => ∫ y in min x b..b, f x y) := by
  have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := b) (f := fun x y => f x (min y b)) h
    (continuous_id.min (continuous_const (y := b)))
  apply c.neg.congr
  intro x
  rw [intervalIntegral.integral_symm b]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [id_eq,uIcc_of_ge (min_le_right x b)] at hy
  exact congrArg (f x) (min_eq_left hy.2)

private lemma trace {b : ℝ} (f : ℝ → Wave)
    (h : Continuous (fun p : ℝ × ℝ => f p.1 (min p.2 b))) :
    Continuous (fun x => f x b - f x (min x b)) := by
  have e : Continuous (fun x => f x b) := by
    simpa using h.comp₂ continuous_id (continuous_const (y := b))
  exact e.sub (h.comp₂ continuous_id continuous_id)

variable {b : ℝ} (hb : b < 0)

private lemma cap {f : Wave} (h : Bulk.Reg f) (hb : b < 0) :
    Continuous (fun x => f (min x b)) :=
  h.comp_continuous (continuous_id.min continuous_const)
    (fun x => (min_le_right x b).trans_lt hb)

private lemma primitive {f : Wave} (h : Bulk.Reg f) (hb : b < 0) :
    Continuous (fun x => ∫ y in min x b..b, f y) :=
  over (fun _ => f) ((cap h hb).comp continuous_snd)

private lemma between {f : Wave} (h : Bulk.Reg f) (hb : b < 0) :
    Continuous (fun p : ℝ × ℝ => ∫ y in min p.1 b..min p.2 b, f y) := by
  have c := primitive h hb
  apply ((c.comp continuous_fst).sub (c.comp continuous_snd)).congr
  intro p
  have neg (x : ℝ) := (min_le_right x b).trans_lt hb
  exact sub_eq_iff_eq_add.mpr (intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (negInterval (neg p.1) (neg p.2))).intervalIntegrable)
    ((h.mono (negInterval (neg p.2) hb)).intervalIntegrable)).symm

variable {r m : ℝ} (l p q : ℝ)

private structure Smooth (A : ℝ → Sample (Δ m) (ix l) p q r) : Prop where
  edge : Continuous (fun x => (A x).edge)
  edge₂ : Continuous (fun x => (A x).edge₂)
  moment : ∀ j : ℕ, Continuous (fun x => (A x).moment j)
  slope : Continuous (fun x => (A x).Y)
  kernel : Continuous (fun t : ℝ × ℝ => (A t.1).G.f (min t.2 (A 0).w.b))

private def side (N : ℂ) (K : Kernel r (Δ m)) (s : ℂ) (hs : s^2 = 1)
    (B : ℝ → ℂ) (x : ℝ) : Sample (Δ m) (ix l) p q r :=
  ⟨(probe b hb x).window l m,{K with A := 0,B := B x},s,hs,extNorm r,N,extNorm q⟩

private lemma smooth (N : ℂ) (K : Kernel r (Δ m)) (s : ℂ) (hs : s^2 = 1)
    {B : ℝ → ℂ} (cb : Continuous B) :
    Smooth l p q (side hb l p q N K s hs B) := by
  let A := side hb l p q N K s hs B
  let U := A 0
  have cf := ccharge U.w U.U
  have cl : Continuous (fun t : ℝ × ℝ =>
      left (min t.1 b) 0 K.v (charge U.w U.U) (min t.2 b)) :=
    continuous_const.add (between (density_cont K.hv cf) hb)
  have cr : Continuous (fun t : ℝ × ℝ =>
      right b (B t.1) K.u (charge U.w U.U) (min t.2 b)) :=
    (cb.comp continuous_fst).add ((primitive (density_cont K.hu cf) hb).comp continuous_snd)
  have sol {f g : Wave} (hf : Bulk.Reg f) (hg : Bulk.Reg g) :
      Continuous (fun t : ℝ × ℝ =>
        combine f g (left (min t.1 b) 0 K.v (charge U.w U.U))
          (right b (B t.1) K.u (charge U.w U.U)) (min t.2 b)) :=
    (((cap hf hb).comp continuous_snd).mul cl).add (((cap hg hb).comp continuous_snd).mul cr)
  have cg : Continuous (fun t : ℝ × ℝ => (A t.1).G.f (min t.2 b)) :=
    sol (f := K.u) (g := K.v)
      (fun x hx => (K.hu.d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (K.hv.d x hx).continuousAt.continuousWithinAt)
  have cv : Continuous (fun t : ℝ × ℝ => (A t.1).G.v (min t.2 b)) :=
    sol (f := K.du) (g := K.dv)
      (fun x hx => (K.hu.dd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (K.hv.dd x hx).continuousAt.continuousWithinAt)
  have ct : Continuous (fun t : ℝ × ℝ => (min t.2 b : ℝ) : ℝ × ℝ → ℝ) :=
    continuous_snd.min continuous_const
  have cz : Continuous (fun t : ℝ × ℝ => ((min t.2 b:ℝ):ℂ)) := continuous_ofReal.comp ct
  have hn (t : ℝ × ℝ) : ((min t.2 b:ℝ):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr ((min_le_right t.2 b).trans_lt hb).ne
  have cs := (cap U.w.cs hb).comp (continuous_snd (X := ℝ))
  have cm : Continuous (fun t : ℝ × ℝ => (-1/((min t.2 b:ℝ):ℂ))^4*U.w.S (min t.2 b)) :=
    ((continuous_const.div cz hn).pow 4).mul cs
  constructor
  · apply Continuous.div_const
    apply trace (b := b) (fun x => flux (Δ m) U.w.S (U.V.f*U.W.f) (dp U.V U.W)
      (A x).G.f (A x).G.v)
    have ck := (cap (U.V.cf.mul U.W.cf) hb).comp (continuous_snd (X := ℝ))
    have cd := (cap (cdp U.V U.W) hb).comp (continuous_snd (X := ℝ))
    exact ((cg.mul (((((continuous_const.mul cs).div cz hn).mul ck).add
      (cs.mul cd)))).sub ((cv.mul cs).mul ck)).div (cz.pow 2) (fun t => pow_ne_zero 2 (hn t))
  · apply trace (b := b) (fun x => (A x).concomitant 2)
    have cw : Continuous (fun t : ℝ × ℝ => U.weight 2 (min t.2 b)) :=
      ((cs.mul ((continuous_const.mul cz).pow 2)).mul
        ((cap U.ce hb).comp continuous_snd)).mul ((cap U.cf hb).comp continuous_snd)
    have csl : Continuous (fun t : ℝ × ℝ => U.logSlope 2 (min t.2 b)) :=
      continuous_const.sub (continuous_const.mul (continuous_const.mul cz))
    exact (cw.mul ((cg.mul csl).sub (cz.mul cv))).div (cz.pow 3) (fun t => pow_ne_zero 3 (hn t))
  · intro j
    apply over (b := b) (fun x y => (-1/(y:ℂ))^4*U.w.S y*(A x).mono j y)
    exact cm.mul (((((continuous_const.mul cz).pow j).mul
      ((cap U.ce hb).comp continuous_snd)).mul ((cap U.cf hb).comp continuous_snd)).mul cg)
  · apply over (b := b) (fun x y => (-1/(y:ℂ))^4*U.w.S y*(vel (dp U.V U.W) y*(A x).G.f y))
    exact cm.mul (((cap (cvel (cdp U.V U.W)) hb).comp continuous_snd).mul cg)

  · exact cg

variable (L : Kernel r (Δ m))

private lemma smooth_plus :
    Smooth l p q (fun x => plus l p q L (probe b hb x)) := by
  let D := minus l p q L (probe b hb 0)
  have c := primitive (density_cont L.hu (ccharge D.w D.U)) hb
  exact smooth hb l p q (extNorm p) L (-1) (by norm_num) c.neg

private lemma smooth_minus :
    Smooth l p q (fun x => minus l p q L (probe b hb x)) := by
  let D := plus l p q L (probe b hb 0)
  let K := backward D.w L (charge D.w D.U)
  have c := primitive (density_cont L.hv (ccharge D.w D.U)) hb
  exact smooth hb l p q (extNorm p) K 1 (by norm_num) c

/-- Joint continuity in the lower endpoint and the inner integration time,
for either branch of the heavy line. -/
theorem probe_kernel :
    Continuous (fun t : ℝ × ℝ => (minus l p q L (probe b hb t.1)).G.f (min t.2 b)) ∧
    Continuous (fun t : ℝ × ℝ => (plus l p q L (probe b hb t.1)).G.f (min t.2 b)) :=
  ⟨(smooth_minus hb l p q L).kernel,(smooth_plus hb l p q L).kernel⟩

private lemma regular_extract (f : Sample (Δ m) (ix l) p q r → ℂ)
    (h : ∀ A, Smooth l p q A → Continuous (fun x => f (A x))) :
    Regular (fun c => extract l p q L c f) := by
  apply of_continuous
  intro b hb
  exact continuous_const.mul
    ((h _ (smooth_minus hb l p q L)).sub (h _ (smooth_plus hb l p q L)))

theorem regular_edge : Regular (fun c => extract l p q L c Sample.edge) :=
  regular_extract l p q L _ (fun _ h => h.edge)

theorem regular_edge₂ : Regular (fun c => extract l p q L c Sample.edge₂) :=
  regular_extract l p q L _ (fun _ h => h.edge₂)

theorem regular_moment (k : ℕ) :
    Regular (fun c => extract l p q L c (fun A => A.moment k)) :=
  regular_extract l p q L _ (fun _ h => h.moment k)

theorem regular_slope : Regular (fun c => extract l p q L c Sample.Y) :=
  regular_extract l p q L _ (fun _ h => h.slope)

theorem regular_integral : Regular (fun c => integral l p q L c) := by
  apply of_continuous
  intro b hb
  simp only [integral_eq]
  exact continuous_const.mul (continuous_const.mul
    ((smooth_minus hb l p q L).slope.sub (smooth_plus hb l p q L).slope))


theorem regular_atSum (a : ℝ) (f : Sample (Δ m) (ix l) (a-q) q r → ℂ)
    (i j k : ℂ) (u : ℕ)
    (e : ∀ A, f A = i*A.edge+j*A.edge₂+k*A.moment u) :
    Regular (fun c => extract l p q L c (fun A => f (A.atSum a))) := by
  apply of_continuous
  intro b hb
  have h (F : ℝ → Sample (Δ m) (ix l) (a-q) q r) (t : Smooth l (a-q) q F) :
      Continuous (fun x => f (F x)) := by
    simp only [e]
    exact (((continuous_const.mul t.edge).add (continuous_const.mul t.edge₂)).add
      (continuous_const.mul (t.moment u)))
  let d := plus l p q L (probe b hb 0)
  let K := backward d.w L (charge d.w d.U)
  let D := minus l p q L (probe b hb 0)
  exact continuous_const.mul
    ((h _ (smooth hb l (a-q) q (extNorm p) K 1 (by norm_num)
      (primitive (density_cont L.hv (ccharge d.w d.U)) hb))).sub
    (h _ (smooth hb l (a-q) q (extNorm p) L (-1) (by norm_num)
      (primitive (density_cont L.hu (ccharge D.w D.U)) hb).neg)))

end Clock.Bulk.SK
