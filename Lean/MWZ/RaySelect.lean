module
public import MWZ.RayUniform
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! All six physical samples agree with real-time damping at every positive common switch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Probe MWZ.Moving MWZ.Spectrum
variable {k r θ : ℝ} (w : Cutoffs) (p : Model) (hk : 0<k) (hr : 0<r)
lemma allowed (ht : 0<θ) (hs : θ≤1) : Allowed θ θ :=
  ⟨ht,hs,by linarith [Real.two_le_pi],by linarith,le_rfl⟩

include hk hr
lemma triple_eq :
    ∀ᶠ s in pos0, ∀ {θ e δ : ℝ}, Allowed θ θ → 0<e → 0≤δ →
      Sector.triple w p k r e δ θ s = Sector.triple w p k r e δ 0 s := by
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := physical hk hr
  filter_upwards [self_mem_nhdsWithin,u,t.eventually u,(t.comp t).eventually u] with s hs x y z
  intro θ e δ h he hd
  have j {v : ℝ} (hv : 0<v) (q : Fits (Geometry.quad k r v) v) :=
    real w p (Action.mu_pos p.principal).ne' hv q h he hd
  have hs' : 0<s := hs
  simp only [Sector.triple,Probe.samples]
  rw [j hs' x,j (Probe.pos p.m hs') y,j (Probe.pos p.m (Probe.pos p.m hs')) z]

theorem six_eq :
    ∀ᶠ s in pos0, ∀ {θ e δ : ℝ}, Allowed θ θ → 0<e → 0≤δ → ∀ z,
      Sector.six w p k r e δ θ s z = Sector.six w p k r e δ 0 s z := by
  have j := triple_eq w p hk hr
  filter_upwards [j,(Probe.scale p.m).eventually j] with s a b
  intro θ e δ h he hd z
  unfold Sector.six
  rw [a h he hd,b h he hd]

variable {s δ : ℝ} (h : Allowed θ θ) (hs : 0<s) (hd : 0≤δ)
def fixedAt (w : Cutoffs) (θ : ℝ) (p : Model) (k r s δ : ℝ) (z : Bool) (n : ℕ) :=
  Sector.six w p k r 0 δ θ (shrink p.m s n) z

include hs hd h
theorem cost_zero (z : Bool) :
    Tendsto (fun v => Tie.sampleAt w p k r s δ z v - fixedAt w θ p k r s δ z v.1)
      Tie.pathFilter (𝓝 0) := by
  obtain ⟨C,n,b⟩ := six_stable w h p hk hr z
  have j := shrinking p.m (Action.mu_pos p.principal) hs
  have f : Tendsto (fun v : ℕ × ℝ => shrink p.m s v.1) Tie.pathFilter pos0 :=
    j.comp (tendsto_fst.mono_left curry_le_prod)
  have g : Tendsto (fun v : ℕ × ℝ => v.2) Tie.pathFilter pos0 :=
    tendsto_snd.mono_left curry_le_prod
  have l := ((Tilt.diagonal_rate.1.comp f).mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at l
  apply squeeze_zero_norm' _ l
  filter_upwards [f.eventually b,f.eventually (six_eq w p hk hr),g.eventually
    (Ioo_mem_nhdsGT one_pos)] with v u a y
  let e := (shrink p.m s v.1)^((1:ℝ)/24)
  have c : 0<e := Real.rpow_pos_of_pos (smaller p.m hs v.1) _
  have x := u c.le hd (le_refl 0) hd
  simp only [gap,sub_zero,abs_of_pos c,sub_self,abs_zero,add_zero] at x
  simp only [Tie.sampleAt,Tie.point,fixedAt,Function.comp_apply]
  rw [a (allowed y.1 y.2.le) c hd z,← a h c hd z]
  exact x

end MWZ.Pure
