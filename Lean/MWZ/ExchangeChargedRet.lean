module
public import MWZ.ExchangeChargedFits
/-! The retarded two-mode combination. Pair the two fluxes at
the same endpoint before estimating them: the derivative terms
cancel and the Wronskian leaves exactly the incident monomial. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {a : Bool} {C : ℝ} {U V : ℝ → Wave}
    {k w f : Wave} {z D : ℂ}

structure Moving (U : ℝ → Wave) (C : ℝ) : Prop where
  size : ∀ q, Growth (U q) (3/2) C
  point : ∀ t : ℝ, t≤ -1 → Tendsto (fun q => U q t) pos0 (𝓝 (U 0 t))

lemma low_monomial (hp : Physical p P) (a : Bool) (u : Moving U C) (v : Moving V C)
    (h : Phase f) (d : Phase w) (hz : z.re= -2) {n : ℕ} (hn : n≤1) :
    Fits p P a (fun q t => exp (f q*t) * (U q t * past n z (w q) (V q) t)) := by
  apply residue_matched hp a (C:=C^2*(2/5))
  constructor
  · intro q
    exact (continuous_const.mul continuous_ofReal).cexp.continuousOn.mul
      ((u.size q).cont.mul (regular_past (v.size q) hn hz (d.imag q)))
  · intro q t ht
    rw [norm_mul,h.unit,one_mul]
    exact product_bound (u.size q) (v.size q) hn hz (d.imag q) ht
  intro t ht
  exact ((h.moves.mul_const _).cexp).mul ((u.point t ht).mul
    (base_limit ht hz hn (.of_forall v.size) (.of_forall fun q => (d.imag q).ge) d.moves v.point))

structure Green (U V : ℝ → Wave) (k : Wave) (D : ℂ) (C : ℝ) : Prop where
  left : Moving U C
  right : Moving V C
  scale : Tendsto k pos0 (𝓝 (k 0))
  wr : ∀ q (t : ℝ), t<0 → deriv (U q) t * V q t - deriv (V q) t * U q t = (t:ℂ)^2

def ret (k : Wave) (D z : ℂ) (w : Wave) (U V : ℝ → Wave) (n : ℕ) (q x : ℝ) :=
  U q x * value (k q) D z (w q) (V q) (deriv (V q)) x n -
  V q x * value (k q) D z (w q) (U q) (deriv (U q)) x n

lemma ret_step (g : Green U V k D C) (q x : ℝ) (hx : x<0) (n : ℕ) (z : ℂ) (w : Wave) :
    ret k D z w U V (n+2) q x =
    ((k q)^2+(w q)^2)⁻¹ * (pw n z (w q) x -
      low n z D * ret k D z w U V n q x -
      mid n z (w q) * ret k D z w U V (n+1) q x) := by
  have b := ofReal_ne_zero.mpr hx.ne
  have i : -(U q x * flux n z (w q) (V q) (deriv (V q)) x) +
      V q x * flux n z (w q) (U q) (deriv (U q)) x = pw n z (w q) x := by
    simp only [ExchangeAbel.flux]
    field_simp
    linear_combination pw n z (w q) x * x * g.wr q x hx
  simp only [ret,value,div_eq_mul_inv]
  linear_combination ((k q)^2+(w q)^2)⁻¹ * i

theorem ret_fits (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (g : Green U V k D C) (h : Phase f) (d : Phase w) (hz : z.re= -2)
    (hn : k 0 ^ 2 + w 0 ^ 2 ≠ 0) (hs : f 0 + w 0 ≠ 0) (n : ℕ) :
    Fits p P a (fun q x => exp (f q*x) * ret k D z w U V n q x) := by
  have b (i : ℕ) (hi : i≤1) : Fits p P a
      (fun q x => exp (f q*x) * ret k D z w U V i q x) := by
    apply ((low_monomial hp a g.left g.right h d hz hi).minus
      (low_monomial hp a g.right g.left h d hz hi)).equal
    intro q x _
    interval_cases i <;> simp only [ret,value,mul_sub]
  induction n using Nat.twoStepInduction with
  | zero => exact b 0 (by decide)
  | one => exact b 1 (by decide)
  | more n i j =>
    have y : Tendsto (fun q => mid n z (w q)) pos0 (𝓝 (mid n z (w 0))) :=
      (d.moves.const_mul _).mul_const _
    have e := ((g.scale.pow 2).add (d.moves.pow 2)).inv₀ hn
    apply (((monomial hp ha a (h.plus d) hz hs n).minus
      (i.scale (N:=fun _ => low n z D) tendsto_const_nhds)).minus (j.scale
      (N:=fun q => mid n z (w q)) y) |>.scale (N:=fun q => ((k q)^2+(w q)^2)⁻¹) e).equal
    intro q t ht
    rw [ret_step g q t (neg ht)]
    simp only [pw,add_mul,exp_add]
    ring
end MWZ.ExchangeCharged
