module
public import MWZ.QuarticLimit
/-! Compare the complex coefficients before adding their conjugates. The relative phase is fixed in the open interval 0<c<1. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


variable (p : Model) (v : ℝ)
def dressing (p : Model) (v : ℝ) := Clock.V (↑(1-p.c:ℝ)) (ix p.l) (Δ v)
def ratio (p : Model) (v : ℝ) := Return.cost p / Δ (-v) * dressing p v

lemma den : Δ (-v) * Δ v = (↑(9/4+v^2:ℝ):ℂ) := by
  simp only [Δ,ix,ofReal_neg,ofReal_add,ofReal_div,ofReal_ofNat,ofReal_pow]
  ring_nf
  rw [I_sq]
  ring

lemma algebra :
    ratio p v =
      (↑((1-p.c)*p.l*p.c/(9/4+v^2):ℝ):ℂ) * I *
        (Δ v + (↑(2*(1-p.c)*p.l^2:ℝ):ℂ) / (Δ v-ix p.l)) := by
  have x := delta_ne v
  have y := delta_ne (-v)
  have z : Δ v - ix p.l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have w : (ix p.l)^2 = -(p.l:ℂ)^2 := by rw [ix,mul_pow,I_sq];ring
  rw [ratio,Return.cost,dressing,Clock.V,w,ofReal_div,←den,ix]
  simp only [ofReal_mul,ofReal_sub,ofReal_one,ofReal_pow,ofReal_ofNat]
  field_simp
  ring

lemma relative_phase :
    (ratio p v).im =
      ((1-p.c)*p.l*p.c/(9/4+v^2)) *
        (3/2 + 2*(1-p.c)*p.l^2*(3/2)/normSq (Δ v-ix p.l)) := by
  rw [algebra]
  have x : (Δ v).re = 3/2 := by norm_num [Δ,ix]
  have y : (Δ v-ix p.l).re = 3/2 := by norm_num [Δ,ix]
  rw [mul_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,add_re,Complex.div_re,
    ofReal_re,ofReal_im,x,y]
  ring

theorem phase_pos (hl : 0<p.l) (hc : 0<p.c) (hn : p.c<1) : 0 < (ratio p v).im := by
  rw [relative_phase]
  have : 0 < 1-p.c := sub_pos.mpr hn
  have z := normSq_nonneg (Δ v-ix p.l)
  positivity

theorem not_real (hl : 0<p.l) (hc : 0<p.c) (hn : p.c<1) (x : ℝ) :
    ratio p v ≠ (x:ℂ) := by
  intro h
  have z := phase_pos p v hl hc hn
  rw [h,ofReal_im] at z
  exact lt_irrefl _ z

theorem at_one (hc : p.c=1) : ratio p v = 0 := by
  simp [ratio,Return.cost,hc,ix]
end MWZ.Quartic
