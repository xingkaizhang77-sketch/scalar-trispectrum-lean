module
public import MWZ.ExchangeChargedVacuum
/-! The homogeneous component surviving at the past end has the
same sign as the hard external leg. Its total frequency stays away
from zero for either SK label. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {r h : ℝ → ℝ} {a : Bool}

def freqAt (r : ℝ → ℝ) (a : Bool) (q : ℝ) := speed a * r q
lemma freq_at (a : Bool) (dr : Tendsto r pos0 (𝓝 (r 0))) : Phase (freqAt r a) := by
  refine ⟨?_,(continuous_ofReal.continuousAt.tendsto.comp dr).const_mul _⟩
  intro q
  cases a <;> simp [freqAt,speed,Dyson.branchSign]

lemma right_pair (p : Model) (a : Bool) :
    ∃ A B : ℂ, Reg (fun t : ℝ => rightMode p a 1 t - exp (speed a*t)*(A*(t:ℂ)+B)) ∧
      (fun t : ℝ => rightMode p a 1 t - exp (speed a*t)*(A*(t:ℂ)+B))
        =O[atBot] fun t : ℝ => t⁻¹ := by
  let v : Vacuum 1 p.m := BD.Schlafli.vacuum zero_lt_one (Action.mu_pos p.principal).ne'
  have r : ∃ A B : ℂ, (fun t : ℝ => rightMode p a 1 t - exp (speed a*t)*(A*(t:ℂ)+B))
        =O[atBot] fun t : ℝ => t⁻¹ := by
    cases a
    · simpa [rightMode,speed,Dyson.branchSign,v,BD.Schlafli.vacuum] using!
        ExchangeMode.free_line v.free v.posData (by norm_num)
    · simpa [rightMode,speed,Dyson.branchSign,v,Vacuum.v,BD.Schlafli.vacuum] using!
        ExchangeMode.free_line v.negative v.negData (by norm_num)
  obtain ⟨A,B,f⟩ := r
  refine ⟨A,B,?_,f⟩
  have m : Reg (rightMode p a 1) :=
    fun _ ht => ((free_pair p a zero_lt_one).2.1.d _ ht).continuousAt.continuousWithinAt
  exact m.sub ((show Continuous (fun t : ℝ => exp (speed a*t)*(A*(t:ℂ)+B)) by fun_prop).continuousOn)

theorem right_fits (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (dr : Tendsto r pos0 (𝓝 (r 0))) (pr : 0<r 0) (hs : Scales h (fun _ => 1)) :
    Fits p P a (fun q x => exp (freqAt r a q*x) * rightMode p a (h q) x) := by
  have dh := hs.limits.1
  have m : Tendsto (fun q => (SoftRetarded.scale (h q))⁻¹) pos0
      (𝓝 (SoftRetarded.scale (h 0))⁻¹) :=
    (((hasDerivAt_id' (h 0:ℂ)).cpow_const (c := 3/2) (ofReal_mem_slitPlane.mpr (hs.pos 0))).continuousAt.tendsto.comp (continuous_ofReal.continuousAt.tendsto.comp dh)).inv₀
      (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (hs.pos 0).ne')))
  let K := fun q => freqAt r a q + freqAt h a q
  have g := (freq_at a dr).plus (freq_at a dh)
  have k : K 0 ≠ 0 := by
    unfold K freqAt
    rw [← mul_add,← ofReal_add]
    exact mul_ne_zero (by cases a <;> simp [speed,Dyson.branchSign])
      (ofReal_ne_zero.mpr (add_pos pr (hs.pos 0)).ne')
  obtain ⟨A,B,u,b⟩ := right_pair p a
  have i := mono_matched hp ha a (1+2) (z:=0) rfl g.imag g.moves k (N:=fun q => A * h q)
    ((continuous_ofReal.continuousAt.tendsto.comp dh).const_mul _)
  have j := mono_matched hp ha a (0+2) (z:=0) rfl g.imag g.moves k (N:=fun _ => B) tendsto_const_nhds
  have f : Fits p P a (fun q x : ℝ => exp (freqAt r a q*x) * rightMode p a 1 (h q*x)) := by
    apply ((i.plus j).plus (scaled_residue hs dr hp a u b)).congr
    intro q e x hx
    have h₁ := ExchangeAbel.neg hx
    rw [show_mono _ _ _ _ _ _ h₁,show_mono _ _ _ _ _ _ h₁,fromCurrent,fromCurrent]
    simp only [Bulk.power,cpow_zero,ofReal_mul,one_mul,freqAt,add_mul,exp_add,pow_zero,pow_one]
    ring_nf
  apply (f.scale (N:=fun q => (SoftRetarded.scale (h q))⁻¹) m).equal
  intro q x hx
  have l := hs.pos q
  have h₁ := ExchangeAbel.neg hx
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  have vv := SoftRetarded.heavy (BD.Schlafli.vacuum l hm)
    (BD.Schlafli.vacuum zero_lt_one hm) hm h₁
  have i : rightMode p a 1 (h q*x) = SoftRetarded.scale (h q) * rightMode p a (h q) x := by
    cases a
    · exact vv.1
    · exact vv.2
  rw [i]
  have n : SoftRetarded.scale (h q) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr l.ne'))
  field_simp

end MWZ.ExchangeCharged
