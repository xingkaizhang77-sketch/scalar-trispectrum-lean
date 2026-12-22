module
public import MWZ.ArmGreen
/-! Exact amplitudes in the phase convention of Clock.AppendixA.
The two weighted harmonics are read from the joint-limit observable. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

open MWZ.Probe MWZ.Spectrum MWZ.Cross
def envelope (k r : ℝ) := k^(-(9/2:ℝ))*r^(-(9/2:ℝ))
def finite (α Λ c l m k r v : ℝ) :=
  2*(envelope k r:ℂ) * conj (extra α Λ c l m v)
def low (α Λ c l m k r : ℝ) :=
  AppendixA.minus (AppendixA.prefactor α Λ m k k r r) c l m - finite α Λ c l m k r m
def high (α Λ c l m k r : ℝ) :=
  AppendixA.plus (AppendixA.prefactor α Λ m k k r r) c l m - finite α Λ c l m k r (-m)

variable {k r h : ℝ} (hk : 0<k) (hr : 0<r) (kr : k<r)

lemma env {x : ℝ} (hx : 0<x) :
    Flux.envelope x = (↑(x^(-(9/2:ℝ))):ℂ) := by
  rw [Flux.envelope,ofReal_cpow hx.le];push_cast;rfl

lemma log_wave (x : ℝ) (hx : 1<x) (w : ℝ) :
    (x:ℂ)^(-ix w) = conj (cis (w*|Real.log x|)) := by
  have h : 0<x := lt_trans one_pos hx
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),← ofReal_log h.le,
    abs_of_pos (Real.log_pos hx),show ↑(Real.log x)*(-ix w) = conj ((↑(w*Real.log x):ℂ)*I) by
      simp [ix];ring,exp_conj,exp_ofReal_mul_I]
  congr 1
  apply Complex.ext <;> simp only [cis,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im] <;>ring

lemma paired (E : ℝ) (θ : ℝ) (z : ℂ) :
    (E:ℂ)*conj (cis θ)*z + conj ((E:ℂ)*conj (cis θ)*z) =
    (↑((2*(E:ℂ)*conj z*cis θ).re):ℂ) := by
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

include hk kr in
theorem shift (ha : p.α ≠ 0) (u : Bool) :
    let K := Geometry.quad k r 0
    let v := index p.m u
    Trace.mode p K u + conj (Trace.mode p K u) =
      (↑((finite p.α p.Λ p.c p.l p.m k r v * cis ((p.l-v)*|Real.log (r/k)|)).re):ℂ) := by
  intro K v
  have h := hk.trans kr
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := Tie.quad hk h
  rw [Trace.mode,show mag (K 1)=k from a,show mag (K 3)=r from b,
    to_three p ha (Flux.index_sq u p),env hk,env h,← ofReal_mul,log_wave _ ((one_lt_div hk).mpr kr),paired]
  rfl

include hk kr in
theorem decomposition (ha : p.α ≠ 0) :
    Local.printedLocal p k r - Trace.harmonics p (Geometry.quad k r 0) =
      (↑((low p.α p.Λ p.c p.l p.m k r * cis ((p.l-p.m)*|Real.log (r/k)|)).re +
        (high p.α p.Λ p.c p.l p.m k r * cis ((p.l+p.m)*|Real.log (r/k)|)).re):ℂ) := by
  have f : (r+r)/(k+k) = r/k := by field_simp
  rw [Local.printedLocal,f,AppendixA.local_components,Trace.harmonics,Fintype.sum_bool,
    shift p hk kr ha true,shift p hk kr ha false]
  simp only [index,ite_true,Bool.false_eq_true,ite_false,sub_neg_eq_add,low,high,
    sub_mul,sub_re,ofReal_add,ofReal_sub]
  ring


theorem measured {θ k r s h : ℝ} (ht : Pure.Allowed θ θ) (hp : 0<p.l)
    (h₁ : 0<k) (h₂ : 0<r) (hs : 0<s) (hh : 0<h) (hrat : k<r/h) (ha : p.α ≠ 0) :
    (h:ℂ)^(9/2:ℂ) * Cross.lateRead θ p k r s h =
      (↑((low p.α p.Λ p.c p.l p.m k (r/h) * cis ((p.l-p.m)*|Real.log ((r/h)/k)|)).re +
        (high p.α p.Λ p.c p.l p.m k (r/h) * cis ((p.l+p.m)*|Real.log ((r/h)/k)|)).re):ℂ) := by
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := Tie.quad h₁ h₂
  obtain ⟨_,_,_,_,_,_,_,c,d⟩ := Tie.quad h₁ (div_pos h₂ hh)
  rw [(Cross.sectors ht p hp h₁ h₂ hs hh hrat ha).1,← decomposition p h₁ hrat ha]
  simp only [Trace.harmonics,Trace.mode,show Span.change (Geometry.quad k r 0) h 1 =
    Geometry.quad k r 0 1 from rfl,show Span.change (Geometry.quad k r 0) h 3 =
    Mean.up h (Geometry.quad k r 0 3) from rfl,Mean.size hh,a,b,c,d]

end MWZ.Arm
