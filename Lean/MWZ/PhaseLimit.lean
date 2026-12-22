module
public import MWZ.PhaseOther
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Link MWZ.Moving MWZ.Window.Late

lemma scale (m : ℝ) : Tendsto (shift m) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using!
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const
        (Real.exp (Real.pi/(2*m)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact shift_pos m hx

lemma nearby (m : ℝ) {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ points m s, P x := by
  have a := (scale m).eventually h
  have b := (scale m).eventually a
  have c := (scale m).eventually b
  have d := (scale m).eventually c
  have e := (scale m).eventually d
  filter_upwards [h,a,b,c,d,e] with s h₀ h₁ h₂ h₃ h₄ h₅
  simpa only [points,locs,period,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_imp,forall_and,forall_eq] using And.intro (And.intro h₀ (And.intro h₂ h₄))
      (And.intro h₁ (And.intro h₃ h₅))

lemma disappears (m : ℝ) {f : ℝ → ℂ} {z : ℂ} (h : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun s => test m s f) (𝓝[>] 0) (𝓝 0) := by
  have v := (scale m).comp (scale m)
  have u := (((h.comp (v.comp v)).sub ((h.comp v).const_mul
    ((gain m:ℂ)^2+(gain m:ℂ)^4))).add (h.const_mul ((gain m:ℂ)^6))).div_const (den m)
  have t := (u.sub (u.comp (scale m))).div_const (2:ℂ)
  rw [sub_self,zero_div] at t
  exact t

lemma subtract (m s : ℝ) (f g : ℝ → ℂ) :
    test m s f - test m s g = test m s (fun x => f x - g x) := by
  unfold test samples
  ring

lemma agree {m s : ℝ} {f g : ℝ → ℂ} (h : ∀ x ∈ points m s, f x = g x) :
    test m s f = test m s g := by
  have a (x : ℝ) (u : locs m x ⊆ points m s) : samples m x f = samples m x g := by
    rw [samples,samples,h _ (u (by simp [locs])),h _ (u (by simp [locs])),h _ (u (by simp [locs]))]
  rw [test,test,a s (fun _ ht => List.mem_append_left _ ht),
    a (shift m s) (fun _ ht => List.mem_append_right _ ht)]

variable (w : Cutoffs) (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
   {X : ℝ → Mom} {a : ℝ}
include pot hg
theorem other_zero (ha : 0<a) (h : Frozen X (Icc 0 a)) (v : ∀ t ∈ Icc 0 a, Crossed (X t)) :
    Tendsto (fun s => test p.m s (fun x => complementary w p (X x))) (𝓝[>] 0) (𝓝 0) := by
  have c := complement w p g pot hg isCompact_Icc h v 0 (left_mem_Icc.mpr ha.le)
  exact disappears _ (c.mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with x hx hxa
    exact ⟨le_of_lt hx,le_of_lt hxa⟩))
end MWZ.Probe
