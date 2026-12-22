module
public import MWZ.ExchangeModeCore
public import MWZ.ExchangeModeSource

/-! The incoming expansion of the physical mixed line. The two
nonintegrable orders keep both logarithmic phases and the same
plane wave. No asymptotic condition is assumed on the hard leg. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel
open MWZ.Window (Model)

variable {p : Model} {P : Bool → Wave}

lemma speed (a : Bool) : (-I*Dyson.branchSign a)^2= -1 := by
  rw [mul_pow,neg_sq,I_sq,Dyson.branch_sq,mul_one]
lemma speed_re (a : Bool) : (-I*Dyson.branchSign a).re=0 := by
  cases a <;> simp [Dyson.branchSign]

def model (s z A B C D : ℂ) (t : ℝ) :=
  exp (s*t) * (A*(t:ℂ) + B + Bulk.power z t * (C*(t:ℂ)+D))

theorem profile (hp : External.Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ A B C D : ℂ, ErrorAt (Δ p.m) (-I*Dyson.branchSign a) (ix (-p.l)) 0
      (fun t => P a t - model (-I*Dyson.branchSign a) (ix (-p.l)) A B C D t) := by
  obtain ⟨U,V,A,e,u,t⟩ := principal hp ha a
  let s := -I*Dyson.branchSign a
  let z := ix (-p.l)
  let J := I*extNorm 1*(-s)
  let K := I*extNorm 1
  have src (x : ℝ) (_hx : x<0) :
      SoftRetarded.bareSource p.l 1 (Dyson.branchSign a) (Dyson.branch_sq a) x =
        basis s z x * (J*x+K) := by
    simp only [SoftRetarded.bareSource,SoftRetarded.source,Bulk.external,light,plane,
      basis,s,z,J,K,ofReal_one,mul_one]
    ring
  obtain ⟨B,W,b,d,eq,h⟩ := initial e t src (speed a) (speed_re a) (by simp [z,ix])
  let L := I*(1-(p.c:ℂ))*χ 1 p.l p.m*extNorm 1
  let A' := (p.c:ℂ)*A
  let B' := (p.c:ℂ)*B
  let C' := L*(-s)
  let D' := (p.c:ℂ)*(J/response s z)+L
  have ext (x : ℝ) (hx : x<0) :
      P a x - model s z A' B' C' D' x =
        (p.c:ℂ)*(U x-first s z A B (J/response s z) x) := by
    rw [u x hx]
    simp only [A',B',C',D',L,model,first,s,z,Dyson.leg,Bulk.external,light,plane,ofReal_one,mul_one]
    ring
  refine ⟨A',B',C',D',_,(p.c:ℂ)*b,(p.c:ℂ)*d,replace_eq (scaled eq (p.c:ℂ)) ext ?_,?_⟩
  · intro x _
    simp only [pair]
    ring
  have c := h.const_mul (p.c:ℂ)
  rw [mul_zero] at c
  apply c.congr'
  filter_upwards [eventually_lt_atBot 0] with x hx
  exact (mul_div_assoc _ _ (x:ℂ)).symm.trans (congrArg (· / (x:ℂ)) (ext x hx).symm)

theorem physical (hp : External.Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ A B C D : ℂ, (fun t : ℝ => P a t - exp (-I*Dyson.branchSign a*t) *
      (A*(t:ℂ) + B + Bulk.power (ix (-p.l)) t * (C*(t:ℂ)+D))) =O[atBot] fun t : ℝ => t⁻¹ := by
  obtain ⟨A,B,C,D,g⟩ := profile hp ha a
  exact ⟨A,B,C,D,first_decay g (speed_re a) (by simp [ix])⟩

end MWZ.ExchangeMode
