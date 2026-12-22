module
public import MWZ.ExchangeModeCore

/-! Incoming unit BD modes through constant order. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel

theorem free_line {u du : Wave} {s m : ℝ} (eq : Free 1 (Δ m) u du)
    (bd : BDData 1 s u du) (hs : s^2=1) :
    ∃ A B : ℂ, (fun t : ℝ => u t - exp (-I*s*t) * (A*(t:ℂ)+B)) =O[atBot] fun t : ℝ => t⁻¹ := by
  let d := -I*s
  have a : d^2= -1 := by rw [show d = -I*s from rfl,mul_pow,neg_sq,I_sq,← ofReal_pow,hs,ofReal_one,mul_one]
  have b : d.re=0 := by simp [d]
  have e : Equation 1 (Δ m) u du (fun _ => 0) := by
    exact ⟨eq.d,fun t ht => by simpa only [zero_add] using eq.dd t ht⟩
  obtain ⟨A,v,_⟩ := bd
  have l : Tendsto (fun t : ℝ => u t/t - A*exp (d*t)) atBot (𝓝 0) := by
    have i := (show Tendsto (fun t : ℝ => u t/t * exp (-d*t)) atBot (𝓝 A)
      by simpa only [Bulk.freq,ofReal_one,mul_one,d] using v).sub_const A
    rw [sub_self] at i
    apply (i.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp (boundedPhase b))).congr
    intro x
    rw [sub_mul,mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
  obtain ⟨B,w⟩ := initial e l (z:=0) (J:=0) (K:=0) (fun _ _ => by simp) a b zero_re
  refine ⟨A,B,?_⟩
  simpa only [first,zero_div,mul_zero,add_zero,d] using first_decay w b zero_re

end MWZ.ExchangeMode
