module
public import MWZ.JoinPhysical
/-! Remove the nonoscillatory order by comparing two measurements
of the same integral. The coefficient of the cubic term is not an input. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def diff (F : ℝ → ℂ) (h : ℝ) :=
  (F (4*h) - (4:ℂ)^3 * F h) / ((↑(4*h:ℝ):ℂ)^(9/2:ℂ))

lemma four : ((4:ℝ):ℂ)^(9/2:ℂ) = 512 := by
  rw [← ofReal_ofNat 9,← ofReal_ofNat 2,← ofReal_div,← ofReal_cpow (by norm_num : (0:ℝ)≤4)]
  have b : (4:ℝ)^(9/2:ℝ) = 512 := by
    rw [show (4:ℝ) = 2^2 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      show (↑(2:ℕ):ℝ)*(9/2:ℝ) = ↑(9:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [b];norm_num

lemma normalize (F : ℝ → ℂ) (b : ℂ) (hh : 0<h) :
    diff F h =
      (F (4*h) - (↑(4*h:ℝ):ℂ)^3 * b) / ((↑(4*h:ℝ):ℂ)^(9/2:ℂ)) -
      (1/8:ℂ) * ((F h - (h:ℂ)^3 * b) / (h:ℂ)^(9/2:ℂ)) := by
  simp only [diff,ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤4) hh.le,four]
  rw [ofReal_ofNat]
  ring

abbrev Labels := Bool × Bool

def modulated (r : ℝ) := tone r 4 - 1/8

lemma modulus (r : ℝ) (hh : 0<h) : ‖tone r h‖=1 := by
  rw [tone,norm_cpow_eq_rpow_re_of_pos hh]; simp [ix]

lemma usable (r : ℝ) : modulated r ≠ 0 := by
  apply sub_ne_zero.mpr
  intro g
  have t := modulus r (by norm_num : (0:ℝ)<4)
  rw [g,norm_div,norm_one,show ‖(8:ℂ)‖ = 8 by norm_num] at t
  norm_num at t

def value (K : Mom) (e : ℝ) (i : Labels) :=
  modulated (freqAt p i) * coeff w p i.1 i.2 K e

include H in
lemma remove (hl : 0<p.l) (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => diff (integral w p K e) h -
       ∑ i : Labels, tone (freqAt p i) h * value w p K e i) pos0 (𝓝 0) := by
  intro K
  have ht := expand w p H hl he
  have g := (ht.comp (Spectrum.shrink (by norm_num : (0:ℝ)<4))).sub (ht.const_mul (1/8:ℂ))
  rw [mul_zero,sub_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [normalize _ (Tilt.leading p K w e) (mem_Ioi.mp hh)]
  have z : profile w p K e (4*h) - 1/8 * profile w p K e h =
      ∑ i : Labels, tone (freqAt p i) h * value w p K e i := by
    simp only [profile,Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    unfold value modulated
    rw [show Spectrum.wave p b a (4*h) = tone (freqAt p (b,a)) 4 * tone (freqAt p (b,a)) h from
      Spectrum.step (by norm_num) (mem_Ioi.mp hh) _,
      show Spectrum.wave p b a h = tone (freqAt p (b,a)) h from rfl]
    ring
  rw [← z]
  dsimp only [K,Function.comp_apply]
  ring
end MWZ.Join
