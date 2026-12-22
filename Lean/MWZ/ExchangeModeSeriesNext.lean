module
public import MWZ.ExchangeSqueezedPathAsymptote

/-! Successive inverse-time corrections for a mixed line of unit momentum.
No restriction on the chemical potential enters the recursion. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel
open MWZ.Window (Model)
variable {s z D : ℂ} {n : ℕ} {U : Wave}

lemma descend (g : ErrorAt D s z n U) (m : s^2 = -1) (r : s.re = 0) (hz : z.re = 0) :
    ∃ a b, ErrorAt D s z (n+1)
      (fun t : ℝ => U t - exp (s*t) * (a + Bulk.power z t * b) / (t:ℂ)^(n+1)) := by
  obtain ⟨V,B,C,e,q⟩ := g
  let u := 0 - (↑(n+1:ℕ):ℂ)
  let v := z - (↑(n+1:ℕ):ℂ)
  let b := -B / response s u
  let d := -C / response s v
  have hb : b*response s u = -B := div_mul_cancel₀ _ (response_ne m (by simp [u];linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
  have hd : d*response s v = -C := div_mul_cancel₀ _ (response_ne m (by simp [v,hz];linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
  have eq := e.sub (sum (scaled (basis_eq m u D) b) (scaled (basis_eq m v D) d))
  have pair_eq (x : ℝ) (hx : x<0) :
      exp (s*x) * ((-1:ℂ)^(n+1)*b + Bulk.power z x * ((-1:ℂ)^(n+1)*d)) / (x:ℂ)^(n+1) =
      pair s z b d (n+1) x := by
    rw [pair,basis_down s 0 _ hx,basis_down s z _ hx,basis_zero,basis]
    rw [neg_eq_neg_one_mul (x:ℂ),mul_pow,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,
      mul_inv,← inv_pow (-1:ℂ),inv_neg,inv_one]
    ring
  refine ⟨(-1:ℂ)^(n+1)*b,(-1:ℂ)^(n+1)*d,_, -(b*residue D u),
    -(d*residue D v),replace_eq eq (fun x hx => congrArg (U x - ·) (pair_eq x hx)) ?_,?_⟩
  · intro x hx
    have w : (x:ℂ)*basis s u x = -basis s (0-n) x := by
      rw [show u = 0-n-1 by unfold u;push_cast;ring,basis_next _ _ hx]
    have j : (x:ℂ)*basis s v x = -basis s (z-n) x := by
      rw [show v = z-n-1 by unfold v;push_cast;ring,basis_next _ _ hx]
    change -(b*residue D u)*basis s u x + -(d*residue D v)*basis s v x = _
    rw [pair,forcing,forcing]
    linear_combination response s u*b*w + response s v*d*j -
      basis s (0-n) x*hb - basis s (z-n) x*hd
  have l := ((pair_decay r hz b d (n+1)).byTime).vanish
  have k := q.sub l
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [eventually_lt_atBot 0] with t ht
  simp only [normal,pair_eq t ht,sub_div]

variable {p : Model} {P : Bool → Wave}

theorem physical_third (hp : External.Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ A B C D E F G H : ℂ, (fun t : ℝ => P a t - exp (-I*Dyson.branchSign a*t) *
      (A*(t:ℂ) + B + Bulk.power (ix (-p.l)) t * (C*(t:ℂ)+D)
       + (E + Bulk.power (ix (-p.l)) t * F)/t
       + (G + Bulk.power (ix (-p.l)) t * H)/(t:ℂ)^2)) =O[atBot] fun t : ℝ => (t^3)⁻¹ := by
  obtain ⟨A,B,C,D,g⟩ := profile hp ha a
  have r := speed_re a
  have h : (ix (-p.l)).re=0 := by simp [ix]
  obtain ⟨E,F,j⟩ := descend g (speed a) r h
  obtain ⟨G,H,w⟩ := descend j (speed a) r h
  refine ⟨A,B,C,D,E,F,G,H,?_⟩
  have l := (w.bound r h).neg_right
  simp only [Odd.neg_pow (show Odd 3 from by decide),inv_neg,neg_neg] at l
  apply l.congr_left
  intro t
  simp only [model]
  ring

end MWZ.ExchangeMode
