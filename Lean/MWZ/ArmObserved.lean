module
public import MWZ.ArmSeparation
/-! The four real oscillations with a common positive logarithm on the
ordered domain and the two nonlocal powers of the internal momentum. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Arm
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)

open Clock.Paper
def nonlocalWave (α Λ c l m k r s : ℝ) :=
  let z := middle α Λ c l m k r
  let X := s^2/((k+k)*(r+r))
  (z * (X:ℂ)^ix m * cis (l*Real.log (r/k))).re +
    (conj z * (X:ℂ)^(-ix m) * cis (l*Real.log (r/k))).re

def localWave (α Λ c l m k r : ℝ) :=
  (low α Λ c l m k r * cis ((l-m)*|Real.log (r/k)|)).re +
   (high α Λ c l m k r * cis ((l+m)*|Real.log (r/k)|)).re

theorem other (α Λ c l m : ℝ) {k r s : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) :
    Moving.a24 α Λ c l m k r s = nonlocalWave α Λ c l m k r s := by
  have hX : 0<s^2/((k+k)*(r+r)) := by positivity
  have f : (r+r)/(k+k) = r/k := by field_simp
  rw [nonlocalWave]
  simp only [middle]
  rw [← AppendixA.nonlocal_components _ _ _ _ _ _ hX]
  simp only [Moving.a24,AppendixA.prefactor,AppendixA.nonlocalSignal,AppendixA.same,
    AppendixA.opposite,Paper.FiniteMatch.vertex,f,neg_mul,ofReal_add,ofReal_sub,ofReal_one]

theorem observed {θ k r s h : ℝ} (ht : Pure.Allowed θ θ) (hp : 0<p.l)
    (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h) (ha : p.α ≠ 0) :
    Cross.waveform θ p k r s h =
      (↑(localWave p.α p.Λ p.c p.l p.m k (r/h) +
       nonlocalWave p.α p.Λ p.c p.l p.m k (r/h) s):ℂ) := by
  rw [Cross.waveform,(Cross.sectors ht p hp hk hr hs hh kr ha).2.limUnder_eq,
      measured p ht hp hk hr hs hh kr ha,other _ _ _ _ _ hk (div_pos hr hh) hs]
  simp only [localWave,ofReal_add]

theorem endpoints {α Λ c l m k r : ℝ} (hc : c=0 ∨ c=1) (hm : 0<m) :
    ‖middle α Λ c l m k r‖ = Real.sqrt (‖low α Λ c l m k r‖ * ‖high α Λ c l m k r‖) := by
  have f (v : ℝ) : finite α Λ c l m k r v = 0 := by
    rcases hc with e|e <;> simp [finite,Spectrum.extra,Spectrum.transfer,AppendixC.coef,e]
  rw [low,high,f,f,sub_zero,sub_zero]
  exact (AppendixA.geometric _ _ _ _ hm).2

open MWZ.Probe MWZ.Spectrum
/-- No coefficient from the appendix appears on the input side.
The term subtracted on the early arm is expressed as a Green boundary. -/
theorem filtered {θ k r s : ℝ} (ht : Pure.Allowed θ θ) (hp : 0<p.l)
    (hk : 0<k) (hr : 0<r) (hs : 0<s) (w : ℝ) {t : ℝ} (htm : t<0) :
    let K := Geometry.quad k r 0
    let A : Wedge.Amps := fun q u =>
      let v := index p.m u
      let F := endValue v v (extNorm k) (homogeneous p k q v) t +
        endValue v (-v) (extNorm k) (homogeneous p k q (-v)) t
      (Join.packet p u (out p (K 1) q) - Moving.phase true * multiplier p *
        (2 * F)/(2*(v:ℂ))) * sumAt (index p.m (!u)) (out p (K 3) (!q))
    Tendsto (Shore.inspect p w (Rim.direct θ p k r s 0)) Wedge.joint (𝓝 (Wedge.group p A w)) := by
  intro K A
  have e : Cross.amplitudes p K = A := by
    funext q u
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := Tie.quad hk hr
    rw [(both p K q u).2,insertion,show mag (K 1)=k from a]
    simp only [A,read p k q _ htm]
  rw [← e]
  exact (Cross.tones ht p hp hk hr hs w).2.1

end MWZ.Arm
