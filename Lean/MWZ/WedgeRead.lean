module
public import MWZ.WedgeUniform
/-! Apply the same sampling operator to arbitrary signed coefficients and an unknown cubic. Coincident frequencies form one group. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Join
variable (A : Amps) (r : ℝ) (F : ℝ → ℂ) (C : ℂ)
def group (r : ℝ) := ∑ i : Labels, if freqAt p i = r then A i.1 i.2 else 0
def scaled (i : Labels) := modulated (freqAt p i) * A i.1 i.2
variable (g : Tendsto (fun h : ℝ => (F h - (h:ℂ)^3*C) / (h:ℂ)^(9/2:ℂ) -
  synthesis p A h) pos0 (𝓝 0))

include g in
lemma remove :
    Tendsto (fun h => diff F h - ∑ i : Labels, tone (freqAt p i) h * scaled p A i)
      pos0 (𝓝 0) := by
  have ht := g
  have g := (ht.comp (Spectrum.shrink (by norm_num : (0:ℝ)<4))).sub (ht.const_mul (1/8:ℂ))
  rw [mul_zero,sub_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [normalize _ C (mem_Ioi.mp hh)]
  have z : synthesis p A (4*h) - 1/8 * synthesis p A h =
      ∑ i : Labels, tone (freqAt p i) h * scaled p A i := by
    simp only [synthesis,Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    unfold scaled modulated
    rw [show Spectrum.wave p b a (4*h) = tone (freqAt p (b,a)) 4 * tone (freqAt p (b,a)) h from
      Spectrum.step (by norm_num) (mem_Ioi.mp hh) _,
      show Spectrum.wave p b a h = tone (freqAt p (b,a)) h from rfl]
    ring
  rw [← z]
  dsimp only [Function.comp_apply]
  ring

lemma isolate_sum (h : ℝ) :
    (∑ i : Labels, tone (freqAt p i) h *
      weight p r (scaled p A) Finset.univ.toList i) =
      tone r h * (modulated r * group p A r) := by
  rw [group,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have g := selected p r (scaled p A) Finset.univ.toList i
  by_cases c : freqAt p i = r
  · rw [g.1 c,ite_eq_left c,scaled,c]
  · rw [g.2 c (by simp),ite_eq_right c,mul_zero,mul_zero,mul_zero]


include g
lemma extract :
    Tendsto (measured p r F) pos0 (𝓝 (group p A r)) := by
  have i := isolate p r (diff F) (scaled p A) Finset.univ.toList (remove p A F C g)
  unfold tracks at i
  simp only [isolate_sum] at i
  have a := i.norm
  rw [norm_zero] at a
  have b : Tendsto (fun h => comb p r (diff F) Finset.univ.toList h /
      tone r h) pos0 (𝓝 (modulated r * group p A r)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ a
    filter_upwards [self_mem_nhdsWithin] with h hh
    have t := modulus r (mem_Ioi.mp hh)
    have v : tone r h ≠ 0 := norm_pos_iff.mp (by rw [t];norm_num)
    rw [div_sub' v,norm_div,t,div_one]
  have z := b.div_const (modulated r)
  rw [mul_div_cancel_left₀ _ (usable r)] at z
  exact z


theorem reconstruct (x : ℝ) :
    rebuild p F x = synthesis p A x := by
  have z (s : ℝ) : limUnder pos0 (measured p s F) = group p A s :=
    (extract p A s F C g).limUnder_eq
  simp only [rebuild,z,group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl

end MWZ.Wedge
