module
public import MWZ.SpectrumTotal
public import Clock.FiniteMatch
/-! Relate the extra complex coefficient to the squeezed three-point
coefficient, including its phase. The signed index is reversed. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed Clock.Paper
variable (p : Model) {v : ℝ}

def transfer (α Λ c l v : ℝ) : ℂ :=
  (1-(c:ℂ)) * l * (α:ℂ)^2 / (4*(Λ:ℂ)^4 * Δ v) * (2:ℂ)^(-Clock.s (l-v))

def extra (α Λ c l m v : ℝ) : ℂ :=
  transfer α Λ c l v * AppendixC.coef .total α c l m (-v)

set_option maxHeartbeats 800000 in
theorem to_three (ha : p.α ≠ 0) (hv : v^2=p.m^2) :
    Flux.strength p v = extra p.α p.Λ p.c p.l p.m v := by
  have hm : 0<p.m := Action.mu_pos p.principal
  have nz : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by intro z;rw [z] at hv;nlinarith)
  have e := Ray.bulk_coeff p (v := -v) ha (by rw [neg_sq,hv])
  have b (g : ℂ) : (-1/(2*(v:ℂ))) * (-(Moving.phase true * multiplier p *
     pinch (Δ v) (2 * (1/2 * (p.α/p.Λ:ℂ) * p.c * (-2*ix v) * g)))) =
     (1-(p.c:ℂ)) * p.l * p.α * p.c * g / ((p.Λ:ℂ)^2 * Δ v) := by
    simp only [multiplier,pinch,Moving.phase,MWZ.sign,ite_true,ix]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp only [Flux.strength,b,e,← sub_eq_add_neg,extra,transfer,AppendixC.coef,AppendixC.weight,
    Clock.sk,InIn.angle]
  push_cast
  ring

theorem transfer_mod (α Λ c l v : ℝ) :
    normSq (transfer α Λ c l v) = (1-c)^2 * l^2 * α^4 / (2*Λ^8 * BD.D v) := by
  have g : normSq ((2:ℂ)^(-Clock.s (l-v))) = 8 := by
    rw [Complex.normSq_eq_norm_sq,show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,
      norm_cpow_eq_rpow_re_of_pos (by norm_num),← Real.rpow_mul_natCast (by norm_num)]
    norm_num [Clock.s,ix]
  rw [transfer,normSq_mul,g,normSq_div,normSq_mul (4*(Λ:ℂ)^4),BD.sqΔ]
  have h : normSq (1-(c:ℂ)) = (1-c)^2 := by rw [← ofReal_one,← ofReal_sub,normSq_ofReal,sq]
  simp only [normSq_mul,h,map_pow,normSq_ofReal]
  norm_num
  ring
end MWZ.Spectrum
