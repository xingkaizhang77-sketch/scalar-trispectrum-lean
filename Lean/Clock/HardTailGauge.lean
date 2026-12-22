module
public import Clock.HardTailAsymptotic
/-! Remove the phase of the direct contact to put the energy equation
in the form needed by the uniform estimate. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn

def Raw (m w r a n : ℝ) (B : ℂ) (M : Wave) : Prop :=
  ∀ x ∈ Icc r a, DifferentiableAt ℝ M x ∧
    P r x*deriv M x + (2*(x:ℂ)^2*Δ (-(n*m))-((x:ℂ)^2-r^2))*M x =
      -I*B*((x:ℂ)+r)^(-s (n*w))*(1/s (n*w)+A r x)

def gauged (w r n : ℝ) (B : ℂ) (M : Wave) : Wave :=
  fun x => n*M x/B*((x:ℂ)+r)^s (n*w)

variable {m w r a n : ℝ}

lemma transform {B : ℂ} {M : Wave} (hr : 0 < r) (hb : B ≠ 0)
    (h : Raw m w r a n B M) :
    Equation m w r a n (gauged w r n B M) := by
  intro x hx
  have h₁ : 0 < x+r := add_pos (hr.trans_le hx.1) hr
  have hn : (x:ℂ)+r ≠ 0 := by exact_mod_cast h₁.ne'
  have hd := (((hasDerivAt_id' (x:ℂ)).add_const (r:ℂ)).cpow_const (c := s (n*w))
    (mem_slitPlane_iff.mpr (.inl (by simpa using h₁)))).comp_ofReal
  rw [cpow_sub _ _ hn,cpow_one,mul_one] at hd
  have e := (((h x hx).1.hasDerivAt.const_mul (n:ℂ)).div_const B).mul hd
  refine ⟨e.differentiableAt,?_⟩
  have k := (h x hx).2
  have v : V m w r n x + (P r x:ℂ)*s (n*w)/((x:ℂ)+r) =
      2*(x:ℂ)^2*Δ (-(n*m))-((x:ℂ)^2-r^2) := by
    unfold P V C D Δ s ix
    push_cast
    field_simp
    ring
  rw [← v,cpow_neg] at k
  have d : ((x:ℂ)+r)^s (n*w) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
  unfold gauged
  erw [e.deriv]
  linear_combination (norm := (field_simp;ring1)) (n/B*((x:ℂ)+r)^s (n*w))*k

theorem leading_raw (hm : 0 < m) (hw : 0 < w) (hr : 0 < r) (ha : r ≤ a)
    (hs : a+r=1) (B : Wave) (M : ℝ → Wave) (hb : ∀ᶠ n in atTop, B n ≠ 0)
    (h : ∀ᶠ n in atTop, Raw m w r a n (B n) (M n)) :
    Tendsto (fun n => n*M n a/B n) atTop (𝓝 (principal m w r a)) := by
  have e := leading hm hw hr ha (fun n => gauged w r n (B n) (M n))
    (by filter_upwards [hb,h] with n hn hg using transform hr hn hg)
  have k : (a:ℂ)+r = 1 := by exact_mod_cast hs
  simpa only [gauged,k,one_cpow,mul_one] using e

end Clock.Bulk.Energy
