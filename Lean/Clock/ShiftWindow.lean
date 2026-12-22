module
public import Clock.Past

/-! Remove the two cutoffs of the inner ordered hard line with the
outer vertex on a fixed window. At finite cutoffs the entire error
and its time derivative have the same two homogeneous coefficients.
Their vanishing therefore suffices for every integrable vertex weight. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

variable {r m : ℝ} (l s : ℝ) (hs : (s:ℂ)^2=1) (N d h : ℂ) (D : Kernel r (Δ m))

/-- Ordered convolution for the full derivative and nonderivative source,
including the opposite branch. -/
def rawMix (c : Cutoffs) :=
  let w := c.window l m
  let U := light r s N hs
  let V := light r (-↑s) N (by simpa using hs)
  w.solve (forward w D (full w V d l h)) _ (cfull w U d l h)

/-- Reduced convolution and local field insertion. -/
def shiftMix (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) (c : Cutoffs) :=
  let w := c.window l m
  let U := light r s N hs
  let V := light r (-↑s) N (by simpa using hs)
  let G := w.solve (forward w D (charge w V)) _ (ccharge w U)
  shiftSol w U G d l h rfl hh

private lemma nontrivial_v : ∃ x : ℝ, x < 0 ∧ D.v x ≠ 0 := by
  by_contra! h
  have hn : (-1:ℝ) < 0 := by norm_num
  have d : D.dv (-1) = 0 := (D.hv.d (-1) hn).unique
    ((hasDerivAt_const (-1:ℝ) (0:ℂ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hn) h))
  have w := D.wr (-1) hn
  simp [h _ hn,d] at w

variable (hm : m ≠ 0) (inU : BDData r (-s) D.u D.du) (inV : BDData r s D.v D.dv)
  (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)
  {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
  (ha : Tendsto (fun i => (C i).a) f atBot)
  (hb : Tendsto (fun i => (C i).b) f future)

include hm inU inV ha hb in
/-- The two endpoint coefficients are independent of the outer time.
The Wronskian supplies a nonzero evaluation of the second basis mode. -/
theorem shift_coefficients :
    ∃ P Q : ι → ℂ, Tendsto P f (𝓝 0) ∧ Tendsto Q f (𝓝 0) ∧
      ∀ (i : ι) (x : ℝ), x < 0 →
        (rawMix l s hs N d h D (C i)).f x - (shiftMix l s hs N d h D hh (C i)).f x =
          D.u x * P i + D.v x * Q i ∧
        (rawMix l s hs N d h D (C i)).v x - (shiftMix l s hs N d h D hh (C i)).v x =
          D.du x * P i + D.dv x * Q i := by
  let U := light r s N hs
  let V := light r (-↑s) N (by simpa using hs)
  let P := fun i => -(-I*d*h)*earlyBracket l U D.v D.dv (C i).a
  let Q := fun i => (-I*d*h) * (earlyBracket l V D.u D.du (C i).a +
    (earlyBracket l U D.u D.du (C i).b - earlyBracket l V D.u D.du (C i).b))
  have e (i : ι) (x : ℝ) (hx : x < 0) :
      (rawMix l s hs N d h D (C i)).f x - (shiftMix l s hs N d h D hh (C i)).f x =
        D.u x * P i + D.v x * Q i := by
    have eq := shift_contour ((C i).window l m) U V D rfl d l h rfl hh x hx
    simp only [rawMix,shiftMix,shiftSol]
    erw [eq,add_sub_cancel_left]
    simp only [pastShift,futureShift,shiftBracket,rate,Cutoffs.window,
      earlyBracket,U,V,Pi.mul_apply,P,Q]
    ring
  have hp : Tendsto P f (𝓝 0) := by
    have p := ((early_zero l (U := U) (light_incoming r s N hs)
      inV.incoming).comp ha).const_mul (-(-I*d*h))
    rwa [mul_zero] at p
  have hq : Tendsto Q f (𝓝 0) := by
    obtain ⟨x,hx,n⟩ := nontrivial_v D
    have y := ((shiftError_zero l s hs N d h D hm inU inV hh x hx C ha hb).sub
      (hp.const_mul (D.u x))).div_const (D.v x)
    rw [mul_zero,sub_zero,zero_div] at y
    apply y.congr
    intro i
    have g : shiftError l s hs N d h D x (C i) = D.u x * P i + D.v x * Q i := e i x hx
    rw [g,add_sub_cancel_left,mul_div_cancel_left₀ _ n]
  refine ⟨P,Q,hp,hq,fun i x hx => ⟨e i x hx,?_⟩⟩
  have d₁ := ((rawMix l s hs N d h D (C i)).first x hx).sub
    ((shiftMix l s hs N d h D hh (C i)).first x hx)
  have d₂ := ((D.hu.d x hx).mul_const (P i)).add ((D.hv.d x hx).mul_const (Q i))
  exact d₁.unique (d₂.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx) (e i)))

private lemma weighted {a b : ℝ} (ha : a < 0) (hb : b < 0)
    {P Q : ι → ℂ} {W u v : Wave} {g k : ι → Wave} (hW : IntervalIntegrable W volume a b)
    (hu : Reg u) (hv : Reg v) (hg : ∀ i, Reg (g i)) (hk : ∀ i, Reg (k i))
    (hP : Tendsto P f (𝓝 0)) (hQ : Tendsto Q f (𝓝 0))
    (e : ∀ i x, x < 0 → g i x - k i x = u x * P i + v x * Q i) :
    Tendsto (fun i => (∫ x in a..b, W x * g i x) - (∫ x in a..b, W x * k i x)) f (𝓝 0) := by
  have t := (hP.const_mul (∫ x in a..b, W x * u x)).add
    (hQ.const_mul (∫ x in a..b, W x * v x))
  rw [mul_zero,mul_zero,add_zero] at t
  apply t.congr
  intro i
  have ai {F : Wave} (h : Reg F) := hW.mul_continuousOn (h.mono (negInterval ha hb))
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((ai hu).mul_const _) ((ai hv).mul_const _),
    ← intervalIntegral.integral_sub (ai (hg i)) (ai (hk i))]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← mul_sub,e i x (negInterval ha hb hx)]
  ring

include hm inU inV ha hb in
/-- On each compact negative-time interval the raw and shifted outer
vertex integrals agree in the joint inner-cutoff limit, for the field
and its first time derivative. -/
theorem shift_window {a b : ℝ} (h₁ : a < 0) (h₂ : b < 0)
    {W : Wave} (hW : IntervalIntegrable W volume a b) :
    let G := fun i => rawMix l s hs N d h D (C i)
    let H := fun i => shiftMix l s hs N d h D hh (C i)
    Tendsto (fun i => (∫ x in a..b, W x * (G i).f x) -
      (∫ x in a..b, W x * (H i).f x)) f (𝓝 0) ∧
    Tendsto (fun i => (∫ x in a..b, W x * (G i).v x) -
      (∫ x in a..b, W x * (H i).v x)) f (𝓝 0) := by
  intro G H
  obtain ⟨P,Q,hP,hQ,e⟩ := shift_coefficients l s hs N d h D hm inU inV hh C ha hb
  constructor
  · exact weighted h₁ h₂ hW (u := D.u) (v := D.v)
      (fun x hx => (D.hu.d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D.hv.d x hx).continuousAt.continuousWithinAt)
      (g := fun i => (G i).f) (k := fun i => (H i).f)
      (fun i => (G i).cont) (fun i => (H i).cont) hP hQ (fun i x hx => (e i x hx).1)
  · exact weighted h₁ h₂ hW (u := D.du) (v := D.dv)
      (fun x hx => (D.hu.dd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D.hv.dd x hx).continuousAt.continuousWithinAt)
      (g := fun i => (G i).v) (k := fun i => (H i).v)
      (fun i x hx => ((G i).second x hx).continuousAt.continuousWithinAt)
      (fun i x hx => ((H i).second x hx).continuousAt.continuousWithinAt)
      hP hQ (fun i x hx => (e i x hx).2)

include hm inU inV hh ha hb in
/-- Window tests of the original error and its outer-time derivative.
The same two cutoff limits work for any integrable test function. -/
theorem shiftError_window {a b : ℝ} (h₁ : a < 0) (h₂ : b < 0)
    {W : Wave} (hW : IntervalIntegrable W volume a b) :
    let E := fun i x => shiftError l s hs N d h D x (C i)
    Tendsto (fun i => ∫ x in a..b, W x * E i x) f (𝓝 0) ∧
    Tendsto (fun i => ∫ x in a..b, W x * deriv (E i) x) f (𝓝 0) := by
  intro E
  let G := fun i => rawMix l s hs N d h D (C i)
  let H := fun i => shiftMix l s hs N d h D hh (C i)
  have int {F : Wave} (h : Reg F) := hW.mul_continuousOn (h.mono (negInterval h₁ h₂))
  obtain ⟨e,d⟩ := shift_window l s hs N d h D hm inU inV hh C ha hb h₁ h₂ hW
  constructor
  · apply e.congr
    intro i
    rw [← intervalIntegral.integral_sub (int (G i).cont) (int (H i).cont)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [← mul_sub]
    rfl
  · apply d.congr
    intro i
    have g : Reg (G i).v := fun x hx => ((G i).second x hx).continuousAt.continuousWithinAt
    have k : Reg (H i).v := fun x hx => ((H i).second x hx).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_sub (int g) (int k)]
    apply intervalIntegral.integral_congr
    intro x hx
    have n := negInterval h₁ h₂ hx
    have dh : HasDerivAt (E i) ((G i).v x - (H i).v x) x :=
      ((G i).first x n).sub ((H i).first x n)
    dsimp only
    rw [dh.deriv,← mul_sub]

end Clock.Bulk
