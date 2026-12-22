module
public import MWZ.SpectrumLarge
public import MWZ.JetRatio
/-! Compare the raw signed integral, not its absolute value, with
the leading expression on a ray of fixed chemical potential to mass
ratio. The regulators go away before the ray tends to infinity. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Branch (Point joint)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def ray (n : ℝ) : Model :=
  if h : 0<n then
    ⟨p.α,p.Λ,p.c,n*p.l,(n*p.m)^2+9/4-(1-p.c)*(n*p.l)^2,p.scale_pos,by
      have r : 0 < (n*p.m)^2 := sq_pos_of_pos (mul_pos h (Action.mu_pos p.principal))
      linarith⟩
  else p

lemma values {n : ℝ} (h : 0<n) :
    (ray p n).α=p.α ∧ (ray p n).Λ=p.Λ ∧ (ray p n).c=p.c ∧ (ray p n).l=n*p.l ∧
      (ray p n).m=n*p.m := by
  rw [ray,dite_eq_left h]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change Real.sqrt ((n*p.m)^2+9/4-(1-p.c)*(n*p.l)^2+(1-p.c)*(n*p.l)^2-9/4) = _
  rw [sub_add_cancel,add_sub_cancel_right,Real.sqrt_sq (show 0 ≤ n * p.m from (mul_pos h (Action.mu_pos p.principal)).le)]

include H in
theorem large (ha : p.α ≠ 0) (hr : p.m<p.l) {s : ℝ} (hs : 0<s) :
    let K := X 0
    let k := mag (K 1)
    let r := mag (K 3)
    Tendsto (fun x : ℝ × Point => (x.1:ℂ) *
      (signal (ray p x.1) s K x.2 -
       TeX.collapsedWave p.α p.Λ p.c (x.1*p.l) (x.1*p.m) (k+k) (r+r) (k*k*r*r)))
      ((atTop : Filter ℝ).curry joint) (𝓝 0) := by
  intro K k r
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have m : 0<p.m := Action.mu_pos p.principal
  apply Spectrum.cascade (Spectrum.comparison (sortedMom K) (Trace.pos H 1) (Trace.pos H 3)
    p.α p.c p.scale_pos m hr b b c c hs)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n h
  obtain ⟨A,B,C,L,M⟩ := values p h
  have v : (ray p n).α ≠ 0 := A.symm ▸ ha
  have a := waveform (ray p n) H (L.symm ▸ mul_pos h (m.trans hr)) v (fun _ => s)
    (.of_forall fun _ => hs)
  dsimp only at a
  rw [Spectrum.restore _ _ v,A,B,C,L,M] at a
  have t := ((a.add_const (TeX.collapsedFinite p.α p.Λ p.c (n*p.l) (n*p.m) k k r r s : ℂ)).sub_const
    (TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r+r) (k*k*r*r) : ℂ)).const_mul (n:ℂ)
  rw [add_comm (-_),← sub_eq_add_neg] at t
  apply t.congr
  intro u
  dsimp only [k,r,K]
  rw [sub_add_cancel]
end MWZ.Surface
