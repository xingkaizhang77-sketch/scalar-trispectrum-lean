module
public import MWZ.MomentOrder
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k r : ℝ}
  (hk : 0<k) (hr : 0<r)
variable {θ s : ℝ} (ht : Allowed θ θ) (hs : 0<s) {m : ℕ} (hm : 0<m)

open MWZ.Join MWZ.Wedge
include hb hp ht hs hm in
theorem observed (ord : smallOrder W p hk hr m) :
    Tendsto (fun h => Join.diff (entry W θ p k r s 0) h -
      ∑ i : Labels, tone (freqAt p i) h * Wedge.scaled p (waves W p hk hr) i)
      pos0 (𝓝 0) := by
  apply recover W ht p hk hr hp hs hm
  intro c hc
  let A := waves W p hk hr
  let C := Tilt.leading p (Geometry.quad k r 0) W
  let F := fun h d => (entry W θ p k r s d h - (h:ℂ)^3*C d) / (h:ℂ)^(9/2:ℂ) -
    synthesis p A h
  have t : ∀ c, 0<c → Tendsto (fun h => F h (path m c h)) pos0 (𝓝 0) :=
    fun _ e => onPath W hb p hp hk hr ht hs hm ord e
  have g := (downshift (F:=F) t (by norm_num : (0:ℝ)<4) hc).sub ((t c hc).const_mul (1/8:ℂ))
  rw [mul_zero,sub_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [normalize _ (C (path m c h)) (mem_Ioi.mp hh)]
  change _ = _ - ∑ i : Labels, tone (freqAt p i) h * Wedge.scaled p A i
  have z : synthesis p A (4*h) - 1/8 * synthesis p A h =
      ∑ i : Labels, tone (freqAt p i) h * Wedge.scaled p A i := by
    simp only [synthesis,Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    unfold Wedge.scaled modulated
    rw [show Spectrum.wave p b a (4*h) = tone (freqAt p (b,a)) 4 * tone (freqAt p (b,a)) h from
      Spectrum.step (by norm_num) (mem_Ioi.mp hh) _,
      show Spectrum.wave p b a h = tone (freqAt p (b,a)) h from rfl]
    ring
  rw [← z]
  dsimp only [F]
  ring


section
variable (A : Amps) (u : ℝ) (F : ℝ → ℂ)
  (g : Tendsto (fun h => Join.diff F h - ∑ i : Labels, tone (freqAt p i) h * Wedge.scaled p A i)
      pos0 (𝓝 0))
include g
lemma extract :
    Tendsto (measured p u F) pos0 (𝓝 (Wedge.group p A u)) := by
  have i := isolate p u (Join.diff F) (Wedge.scaled p A) Finset.univ.toList g
  unfold tracks at i
  simp only [Wedge.isolate_sum] at i
  have a := i.norm
  rw [norm_zero] at a
  have b : Tendsto (fun h => comb p u (Join.diff F) Finset.univ.toList h /
      tone u h) pos0 (𝓝 (modulated u * Wedge.group p A u)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ a
    filter_upwards [self_mem_nhdsWithin] with h hh
    have t := modulus u (mem_Ioi.mp hh)
    have v : tone u h ≠ 0 := norm_pos_iff.mp (by rw [t];norm_num)
    rw [div_sub' v,norm_div,t,div_one]
  have z := b.div_const (modulated u)
  rw [mul_div_cancel_left₀ _ (usable u)] at z
  exact z


theorem reconstruct (x : ℝ) :
    rebuild p F x = synthesis p A x := by
  have z (s : ℝ) : limUnder pos0 (measured p s F) = Wedge.group p A s :=
    (extract p A s F g).limUnder_eq
  simp only [rebuild,z,Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl


end

end MWZ.Moment

