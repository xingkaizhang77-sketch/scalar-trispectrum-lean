module
public import MWZ.RayChannel
public import MWZ.ShoreEffects
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Switch error for a physical family. The constant does not depend on the positive soft momentum. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Probe MWZ.Moving MWZ.Spectrum
variable {k r θ : ℝ} (w : Cutoffs) (h : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r)
def Stable (F : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ C, 0≤C ∧ ∀ᶠ s in pos0, ∀ {e δ f γ : ℝ}, 0≤e → 0≤δ → 0≤f → 0≤γ →
    ‖F s e δ-F s f γ‖ ≤ C*gap e δ f γ

variable {F G : ℝ → ℝ → ℝ → ℂ}
lemma Stable.trans (a : Stable F) {g : ℝ → ℝ} (t : Tendsto g pos0 pos0) :
    Stable (fun s => F (g s)) := by
  obtain ⟨C,n,u⟩ := a
  exact ⟨C,n,t.eventually u⟩

lemma Stable.const (a : Stable F) (z : ℂ) : Stable (fun s e δ => z * F s e δ) := by
  obtain ⟨C,n,u⟩ := a
  refine ⟨‖z‖*C,by positivity,?_⟩
  filter_upwards [u] with s hs
  intro e δ f γ x y v b
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs x y v b) (norm_nonneg _)

lemma Stable.add (a : Stable F) (b : Stable G) : Stable (fun s e δ => F s e δ + G s e δ) := by
  obtain ⟨C,n,u⟩ := a
  obtain ⟨D,m,v⟩ := b
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [u,v] with s hs ht
  intro e δ f γ x y l r
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs x y l r) (ht x y l r))

include hk hr h
theorem uniform :
    Stable (fun s e δ => Sector.sum w θ p (Geometry.quad k r s) s e δ collapsed) := by
  let σ := min k r/4
  have m := lt_min hk hr
  have a : 0<σ := by unfold σ;positivity
  have b : 3*σ<min k r := by unfold σ;linarith
  have c : Balanced (Geometry.quad k r 0) σ := by
    obtain ⟨x,y,z,u⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr m.le)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro n hn
      interval_cases n <;> simp [Geometry.quad,Link.mom,x,y,z,u,hk,hr]
    all_goals simp [Geometry.quad,Link.mom,x,y,z,u,(lt_min_iff.mp b).1,(lt_min_iff.mp b).2]
  obtain ⟨C,n,u⟩ := channel w h p c (S:=collapsed) (fun _ i => i)
  refine ⟨C,n,?_⟩
  filter_upwards [Ioo_mem_nhdsGT a] with s hs
  intro e δ f γ he hd hf hg
  refine u ?_ hs.1 hs.2.le he hd hf hg
  obtain ⟨d,l,v,g⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr m.le)
  obtain ⟨d',l',v',g'⟩ := Geometry.lengths hk hr (s:=s) ⟨hs.1.le,by linarith [hs.2]⟩
  intro i hi
  interval_cases i <;> simp [Geometry.quad,Link.mom,d,l,v,g,d',l',v',g']

theorem triple_stable : Stable (fun s e δ => Sector.triple w p k r e δ θ s) := by
  have v := uniform w h p hk hr
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := v.trans t
  have d := (((u.trans t).add (u.const (-((gain p.m:ℂ)^2+(gain p.m:ℂ)^4)))).add
    (v.const ((gain p.m:ℂ)^6))).const (den p.m)⁻¹
  simpa only [Sector.triple,Probe.samples,sub_eq_add_neg,neg_mul,div_eq_inv_mul] using d

theorem six_stable (z : Bool) : Stable (fun s e δ => Sector.six w p k r e δ θ s z) := by
  have u := triple_stable w h p hk hr
  have v := (u.add ((u.trans (Probe.scale p.m)).const (if z then -1 else 1))).const (2:ℂ)⁻¹
  simpa only [Sector.six,div_eq_inv_mul] using v

end MWZ.Pure
