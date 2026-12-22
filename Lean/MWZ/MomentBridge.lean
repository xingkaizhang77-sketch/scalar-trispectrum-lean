module
public import MWZ.MomentEnds
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

/-- Only finitely many positive step multiples enter the comparison for any fixed order. -/
lemma extrapolate (G : ℝ → ℝ → ℂ) (D : ℝ → ℝ) (n : ℕ)
    (pos : ∀ c : ℝ, 0<c → Tendsto (fun h => G h (c*D h)) pos0 (𝓝 0))
    (van : Tendsto (fun h => diff (D h) (G h) n 0) pos0 (𝓝 0)) :
    Tendsto (fun h => G h 0) pos0 (𝓝 0) := by
  have p (j : ℕ) (c : ℝ) (hc : 0<c) :
      Tendsto (fun h => diff (D h) (G h) j (c*D h)) pos0 (𝓝 0) := by
    induction j generalizing c with
    | zero => exact pos c hc
    | succ j ih =>
      simpa only [diff,add_mul,one_mul,sub_zero] using
        (ih c hc).sub (ih (c+1) (by positivity))
  induction n with
  | zero => exact van
  | succ n ih =>
    apply ih
    simpa only [diff,zero_add,one_mul,sub_add_cancel] using van.add (p n 1 one_pos)

variable {θ k r s : ℝ} (W : Cutoffs) (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r) (hp : 0<p.l) (hs : 0<s)

open MWZ.Probe MWZ.Moving
def path (m : ℕ) (c h : ℝ) := c*h^(1/(m:ℝ))
lemma positive_path (m : ℕ) {c h : ℝ} (hc : 0<c) (hh : 0<h) : 0<path m c h :=
  mul_pos hc (Real.rpow_pos_of_pos hh _)
lemma shrinks {m : ℕ} (hm : 0<m) {c : ℝ} (hc : 0<c) :
    Tendsto (path m c) pos0 pos0 := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have t : 0<1/(m:ℝ) := by positivity
    unfold path
    simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow t.ne',mul_zero] using
      (((continuousAt_id.rpow_const (p:=1/(m:ℝ)) (Or.inr t.le)).const_mul c :
        ContinuousAt (fun h : ℝ => c*h^(1/(m:ℝ))) 0).continuousWithinAt (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with h hh using positive_path _ hc (mem_Ioi.mp hh)

def entry (W : Cutoffs) (θ : ℝ) (p : Model) (k r s : ℝ) (d : ℝ) (h : ℝ) :=
  reading W θ p k r s false h d

include ht hk hr hp hs in
theorem recover {m : ℕ} (hm : 0<m) (g : ℝ → ℂ)
    (pos : ∀ c : ℝ, 0<c → Tendsto (fun h =>
      Join.diff (entry W θ p k r s (path m c h)) h - g h) pos0 (𝓝 0)) :
    Tendsto (fun h => Join.diff (entry W θ p k r s 0) h - g h) pos0 (𝓝 0) := by
  apply extrapolate (fun h d => Join.diff (entry W θ p k r s d) h - g h)
    (fun h => h^(1/(m:ℝ))) (18*m) pos
  have e := annihilate W ht p hk hr hp hs (power_mesh m hm) false
  apply e.congr'
  filter_upwards with h
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 18*m≠0)
  rw [diff_sub,e,diff_fixed,sub_zero]
  rfl

lemma downshift {m : ℕ} {F : ℝ → ℝ → ℂ}
    (p : ∀ c : ℝ, 0<c → Tendsto (fun h => F h (path m c h)) pos0 (𝓝 0))
    {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    Tendsto (fun h => F (a*h) (path m c h)) pos0 (𝓝 0) := by
  have v := Real.rpow_pos_of_pos ha (1/(m:ℝ))
  apply ((p (c/a^(1/(m:ℝ))) (by positivity)).comp (Spectrum.shrink ha)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply,path,Real.mul_rpow ha.le (mem_Ioi.mp hh).le]
  rw [← mul_assoc,div_mul_cancel₀ _ v.ne']

end MWZ.Moment

