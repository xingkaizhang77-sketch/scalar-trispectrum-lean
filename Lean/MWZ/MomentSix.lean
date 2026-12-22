module
public import MWZ.MomentMass
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

open MWZ.Probe MWZ.Moving
variable {W : Cutoffs} {θ k r s : ℝ} {n : ℕ} {F G : Cutoffs → ℝ → ℝ → ℝ → ℂ}

lemma Estimate.trans (a : Estimate W n F) {g : ℝ → ℝ} (t : Tendsto g pos0 pos0) :
    Estimate W n (fun X h s => F X h (g s)) := by
  obtain ⟨C,c,u⟩ := a
  exact ⟨C,c,t.eventually u⟩
lemma Estimate.const (a : Estimate W n F) (z : ℂ) :
    Estimate W n (fun X h s d => z*F X h s d) := by
  obtain ⟨C,c,u⟩ := a
  refine ⟨‖z‖*C,by positivity,?_⟩
  filter_upwards [u] with s hs
  intro h hh hu d hd
  rw [diff_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hs hh hu hd) (norm_nonneg z)).trans (by exact le_of_eq (by ring))
lemma Estimate.add (a : Estimate W n F) (b : Estimate W n G) :
    Estimate W n (fun X h s d => F X h s d+G X h s d) := by
  obtain ⟨C,c,u⟩ := a
  obtain ⟨D,v,m⟩ := b
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [u,m] with s hs js
  intro h hh hu d hd
  rw [diff_add,mul_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hs hh hu hd) (js hh hu hd))

variable (W : Cutoffs) (ht : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r) (n : ℕ)
include ht hk hr
theorem triple :
    Estimate W n (fun X h t d => Sector.triple X p k (r/h) 0 (d/h) θ t) := by
  have v := uniform W hk hr ht p n
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := v.trans t
  have d := (((u.trans t).add (u.const (-((gain p.m:ℂ)^2+(gain p.m:ℂ)^4)))).add
    (v.const ((gain p.m:ℂ)^6))).const (den p.m)⁻¹
  simpa only [Sector.triple,Probe.samples,sub_eq_add_neg,neg_mul,div_eq_inv_mul] using d

theorem six (z : Bool) :
    Estimate W n (fun X h t d => Sector.six X p k (r/h) 0 (d/h) θ t z) := by
  have u := triple W ht p hk hr n
  have v := (u.add ((u.trans (Probe.scale p.m)).const (if z then -1 else 1))).const (2:ℂ)⁻¹
  simpa only [Sector.six,div_eq_inv_mul] using v

omit ht hk hr in
lemma diff_lim {α : Type} {l : Filter α} {f : α → ℝ → ℂ} {g : ℝ → ℂ}
    (t : ∀ y, 0≤y → Tendsto (fun x => f x y) l (𝓝 (g y)))
    (n : ℕ) {d y : ℝ} (hd : 0≤d) (hy : 0≤y) :
    Tendsto (fun x => diff d (f x) n y) l (𝓝 (diff d g n y)) := by
  induction n generalizing y with
  | zero => exact t y hy
  | succ n ih => exact (ih hy).sub (ih (add_nonneg hy hd))

variable (hp : 0<p.l) (hs : 0<s)
include hp hs
def reading (W : Cutoffs) (θ : ℝ) (p : Model) (k r s : ℝ) (z : Bool) (h δ : ℝ) :=
  if hh : 0<h then Pure.result (Span.phys W hh) θ p k (r/h) s (δ/h) z else 0

theorem bound_reading (z : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ h in pos0, ∀ {d : ℝ}, 0≤d →
      ‖diff d (reading W θ p k r s z h) n 0‖ ≤ h⁻¹^12*((2*d)^n*C) := by
  obtain ⟨C,c,u⟩ := six W ht p hk hr n z
  refine ⟨C,c,?_⟩
  have m : ∀ᶠ h in pos0, -1<h*W.b := (Mean.towards W.hb).eventually
    (show ∀ᶠ b in future, -1<b from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)))
  filter_upwards [m,Ioo_mem_nhdsGT (div_pos hr hk),Ioo_mem_nhdsGT one_pos] with h hb hv hx
  have g : k<r/h := (lt_div_iff₀ hv.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hv.2))
  let X := Span.phys W hv.1
  have l : -1≤X.b := hb.le
  intro d hd
  have t (δ : ℝ) (j : 0≤δ) :
      Tendsto (fun i => fixedAt X θ p k (r/h) s (δ/h) z i) atTop
        (𝓝 (reading W θ p k r s z h δ)) := by
    have y := div_nonneg j hv.1.le
    rw [reading,dite_eq_left hv.1]
    apply Tendsto.congr' (at_ray X ht p hk (hk.trans g) hs y z)
    rcases y.eq_or_lt with e|e
    · rw [← e]
      exact (Pure.no_switch X l ht p hp hk g hs z).1
    rw [recovers X l ht p hp hk g hs e]
    exact Pure.soft X l ht p hp hk g hs e z
  apply le_of_tendsto (diff_lim (f:=fun i y => fixedAt X θ p k (r/h) s (y/h) z i)
    t n hd le_rfl).norm
  filter_upwards [(shrinking p.m (Action.mu_pos p.principal) hs).eventually u] with i hi
  exact hi hv.1 hx.2.le hd

end MWZ.Moment

