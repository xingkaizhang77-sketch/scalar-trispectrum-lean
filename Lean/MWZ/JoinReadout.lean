module
public import MWZ.JoinFilter
/-! Demodulate and restore the full oscillation from samples alone.
There is no supplied complex amplitude, phase or cubic counterterm. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
variable (r : ℝ) (F : ℝ → ℂ)

def measured (h : ℝ) :=
  comb p r (diff F) Finset.univ.toList h / tone r h / modulated r

def groupAt (K : Mom) (e : ℝ) :=
  ∑ i : Labels, if freqAt p i = r then coeff w p i.1 i.2 K e else 0

lemma isolate_sum (K : Mom) (e h : ℝ) :
    (∑ i : Labels, tone (freqAt p i) h *
      weight p r (value w p K e) Finset.univ.toList i) =
      tone r h * (modulated r * groupAt w p r K e) := by
  rw [groupAt,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have g := selected p r (value w p K e) Finset.univ.toList i
  by_cases c : freqAt p i = r
  · rw [g.1 c,ite_eq_left c,value,c]
  · rw [g.2 c (by simp),ite_eq_right c,mul_zero,mul_zero,mul_zero]

include H in
lemma readout (hl : 0<p.l) (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (measured p r (integral w p K e)) pos0 (𝓝 (groupAt w p r K e)) := by
  intro K
  have i := isolate p r (diff (integral w p K e)) (value w p K e) Finset.univ.toList
    (remove w p H hl he)
  unfold tracks at i
  simp only [isolate_sum] at i
  have a := i.norm
  rw [norm_zero] at a
  have b : Tendsto (fun h => comb p r (diff (integral w p K e)) Finset.univ.toList h /
      tone r h) pos0 (𝓝 (modulated r * groupAt w p r K e)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ a
    filter_upwards [self_mem_nhdsWithin] with h hh
    have t := modulus r (mem_Ioi.mp hh)
    have v : tone r h ≠ 0 := norm_pos_iff.mp (by rw [t];norm_num)
    rw [div_sub' v,norm_div,t,div_one]
  have z := b.div_const (modulated r)
  rw [mul_div_cancel_left₀ _ (usable r)] at z
  exact z

def rebuild (h : ℝ) :=
  ∑ s ∈ Finset.univ.image (freqAt p), tone s h * limUnder pos0 (measured p s F)

include H in
theorem restore_profile (hl : 0<p.l) (he : 0<e) (h : ℝ) :
    let K := sortedMom (X 0)
    rebuild p (integral w p K e) h = profile w p K e h := by
  intro K
  have g (s : ℝ) : limUnder pos0 (measured p s (integral w p K e)) =
      groupAt w p s K e := (readout w p H s hl he).limUnder_eq
  simp only [rebuild,g,groupAt,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl
end MWZ.Join
