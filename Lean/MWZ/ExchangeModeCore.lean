module
public import MWZ.ExchangeModeSeries

/-! The first constant corrections are fixed by the forcing and the
leading incoming amplitude. The error equation is retained, so the
expansion can be continued to higher inverse powers. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel
variable {s z D A J K : ℂ} {n : ℕ} {U V F : Wave}

def pair (s z b d : ℂ) (n : ℕ) (x : ℝ) :=
  b*basis s (0-n) x + d*basis s (z-n) x

def ErrorAt (D s z : ℂ) (n : ℕ) (U : Wave) : Prop :=
  ∃ V : Wave, ∃ b d : ℂ, Equation 1 D U V (pair s z b d n) ∧ Tendsto (normal U) atBot (𝓝 0)

lemma pair_decay (r : s.re = 0) (h : z.re = 0) (b d : ℂ) (n : ℕ) :
    Decay n (pair s z b d n) :=
  ((basis_decay r (show (0-(n:ℂ)).re = -(n:ℝ) by simp)).scale b).add
    ((basis_decay r (show (z-(n:ℂ)).re = -(n:ℝ) by simp [h])).scale d)

lemma ErrorAt.bound (g : ErrorAt D s z n U) (r : s.re = 0) (h : z.re = 0) :
    Decay (n+1) U := by
  obtain ⟨_,b,d,m,l⟩ := g
  exact recover m l (pair_decay r h b d n)

lemma replace_eq {U' F' : Wave} (e : Equation 1 D U V F) (a : ∀ x : ℝ, x<0 → U' x = U x)
    (b : ∀ x : ℝ, x<0 → F' x = F x) : Equation 1 D U' V F' := by
  refine ⟨fun t ht => (e.first t ht).congr_of_eventuallyEq
    ((eventually_lt_nhds ht).mono fun x h => a x h),?_⟩
  intro x hx
  rw [a _ hx,b _ hx]
  exact e.second _ hx

lemma response_ne (m : s^2 = -1) (hz : z.re ≤ 0) : response s z ≠ 0 := by
  have u : s ≠ 0 := by intro e; rw [e] at m;norm_num at m
  have v : z ≠ 1 := by intro e;rw [e,one_re] at hz;linarith
  simp [response,u,sub_ne_zero.mpr v]

def first (s z A b d : ℂ) (x : ℝ) :=
  exp (s*x) * (A*(x:ℂ) + b + Bulk.power z x * d)

theorem initial (eq : Equation 1 D U V F)
    (h : Tendsto (fun t : ℝ => U t/t - A*exp (s*t)) atBot (𝓝 0))
    (u : ∀ t : ℝ, t<0 → F t = basis s z t * (J*t+K))
    (m : s^2 = -1) (r : s.re = 0) (hz : z.re = 0) :
    ∃ b : ℂ, ErrorAt D s z 0
      (fun t => U t - first s z A b (J/response s z) t) := by
  let b := -(A*residue D 1) / response s 0
  let d := J / response s z
  have hb : b*response s 0 = -(A*residue D 1) :=
    div_mul_cancel₀ _ (response_ne m (by simp))
  have hd : d*response s z = J := div_mul_cancel₀ _ (response_ne m hz.le)
  have e := eq.sub (sum (scaled (basis_eq m 1 D) (-A))
    (sum (scaled (basis_eq m 0 D) b) (scaled (basis_eq m z D) d)))
  refine ⟨b,_, -(b*residue D 0),K-d*residue D z,replace_eq e ?_ ?_,?_⟩
  · intro x _
    simp only [first,basis,d,Bulk.power,cpow_one,cpow_zero,ofReal_neg]
    ring
  · intro x hx
    rw [u _ hx]
    simp only [pair,Nat.cast_zero,sub_zero,forcing,basis_one,basis_zero,show response s 1 = 0 by simp [response]]
    linear_combination exp (s*x)*x*hb + basis s z x*x*hd
  have v := ((pair_decay r hz b d 0).byTime).vanish
  apply (show Tendsto (fun t : ℝ => U t/t - A*exp (s*t)-pair s z b d 0 t/t) atBot (𝓝 0)
    by simpa only [sub_zero] using h.sub v).congr'
  filter_upwards [eventually_lt_atBot 0] with x hx
  change _ = (U x-first s z A b d x)/x
  have t := ofReal_ne_zero.mpr hx.ne
  simp only [first,pair,Nat.cast_zero,sub_zero,basis,Bulk.power,cpow_zero]
  field_simp
  ring

lemma first_decay {W : Wave} (eq : ErrorAt D s z 0 W) (r : s.re=0) (h : z.re=0) :
    W =O[atBot] fun t : ℝ => t⁻¹ := by
  simpa [Decay] using (eq.bound r h).neg_right

end MWZ.ExchangeMode
