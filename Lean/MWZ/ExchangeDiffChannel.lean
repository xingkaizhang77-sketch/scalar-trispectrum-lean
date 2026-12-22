module
public import MWZ.ExchangeDiffTrees
/-! Sum the high differences over signs and all selected Wick routings.
The six samples include the local and nonlocal choices. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure
open MWZ.Window.Split MWZ.Probe MWZ.Moving MWZ.Spectrum

lemma zero_diff (e : ℝ) (M : ℕ) (x : ℝ) : diff e (fun _ => 0) M x = 0 := by
  induction M generalizing x with
  | zero => rfl
  | succ m ih => rw [diff,ih,ih,sub_zero]

lemma Bound.sum {M : ℕ} {K : Mom} {σ : ℝ} {ι : Type} [Fintype ι]
    {F : ι → Cutoffs → Mom → ℝ → ℝ → ℂ} (h : ∀ i, Bound M K σ (F i)) :
    Bound M K σ (fun w k s e => ∑ i, F i w k s e) := by
  unfold Bound at h
  choose C a b using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => a i),?_⟩
  intro w hw k s e t m u v x y
  rw [diff_sum e (fun i => F i w k s),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun i _ => b i w hw m u v x y)

variable (M : ℕ) {θ σ : ℝ} (h : Allowed θ θ) (p : Model) {K : Mom}
section
variable (B : Pure.Balanced K σ)
include h B

lemma signs (q : Bool) (i : Pick) :
    Bound M K σ (fun w k s e => Sector.full w θ p k s e 0 q i) := by
  have empty : Bound M K σ (fun _ _ _ _ => 0) := ⟨0,le_rfl,by intros; simp [zero_diff]⟩
  cases i with
  | a x y => exact Bound.sum (tree2 M h p q B x y)
  | b x y => exact Bound.sum (tree3 M h p q B x y)
  | c x y z =>
    cases z
    · exact Bound.sum (tree4 M h p q B x y)
    · exact empty
  | _ => exact empty

theorem channel {S : List Item} (hS : S ⊆ collapsed) :
    Bound M K σ (fun w k s e => Sector.sum w θ p k s e 0 S) := by
  induction S with
  | nil =>
    simp only [Sector.sum,List.map_nil,List.sum_nil]
    exact ⟨0,le_rfl,by intros; simp [zero_diff]⟩
  | cons i S ih =>
    have j := List.cons_subset.mp hS
    obtain ⟨C,c,F⟩ := signs M h p (balanceRoute B j.1) i.q i.d
    obtain ⟨D,d,G⟩ := ih j.2
    refine ⟨C+D,add_nonneg c d,?_⟩
    intro w hw k s e d m hs hs' he hd
    simp only [Sector.sum,List.map_cons,List.sum_cons,add_mul]
    erw [diff_add e (fun u => Sector.full w θ p (i.reroute k) s u 0 i.q i.d)
      (fun u => Sector.sum w θ p k s u 0 S)]
    exact (norm_add_le _ _).trans (add_le_add (F w hw (sameRoute m j.1) hs hs' he hd)
      (G w hw m hs hs' he hd))
end

def Uniform (M : ℕ) (F : ℝ → Cutoffs → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w : Cutoffs, -1≤w.b → ∀ d e, 0≤d → 0≤e →
    ‖diff e (F s w) M d‖ ≤ C*((2*e)^M/(-w.b)^12)

variable {F G : ℝ → Cutoffs → ℝ → ℂ}
lemma Uniform.trans {M : ℕ} (a : Uniform M F) {g : ℝ → ℝ} (t : Tendsto g pos0 pos0) :
    Uniform M (fun s => F (g s)) := by
  obtain ⟨C,n,u⟩ := a
  exact ⟨C,n,t.eventually u⟩

lemma Uniform.const {M : ℕ} (a : Uniform M F) (z : ℂ) :
    Uniform M (fun s w e => z * F s w e) := by
  obtain ⟨C,n,u⟩ := a
  refine ⟨‖z‖*C,by positivity,?_⟩
  filter_upwards [u] with s hs
  intro w hw d e hd he
  rw [diff_smul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs w hw d e hd he) (norm_nonneg _)

lemma Uniform.add {M : ℕ} (a : Uniform M F) (b : Uniform M G) :
    Uniform M (fun s w e => F s w e + G s w e) := by
  obtain ⟨C,n,u⟩ := a
  obtain ⟨D,m,v⟩ := b
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [u,v] with s hs ht
  intro w hw d e hd he
  rw [diff_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs w hw d e hd he) (ht w hw d e hd he))

variable {k r : ℝ} (hk : 0<k) (hr : 0<r)
include hk hr h
theorem uniform :
    Uniform M (fun s w e => Sector.sum w θ p (Geometry.quad k r s) s e 0 collapsed) := by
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
  obtain ⟨C,n,u⟩ := ExchangeDiff.channel M h p c (S:=collapsed) (fun _ i => i)
  refine ⟨C,n,?_⟩
  filter_upwards [Ioo_mem_nhdsGT a] with s hs
  intro w hw d e hd he
  refine u w hw ?_ hs.1 hs.2.le he hd
  obtain ⟨d,l,v,g⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr m.le)
  obtain ⟨d',l',v',g'⟩ := Geometry.lengths hk hr (s:=s) ⟨hs.1.le,by linarith [hs.2]⟩
  intro i hi
  interval_cases i <;> simp [Geometry.quad,Link.mom,d,l,v,g,d',l',v',g']

theorem triple_stable : Uniform M (fun s w e => Sector.triple w p k r e 0 θ s) := by
  have v := uniform M h p hk hr
  have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  have u := v.trans t
  have d := (((u.trans t).add (u.const (-((gain p.m:ℂ)^2+(gain p.m:ℂ)^4)))).add
    (v.const ((gain p.m:ℂ)^6))).const (den p.m)⁻¹
  simpa only [Sector.triple,Probe.samples,sub_eq_add_neg,neg_mul,div_eq_inv_mul] using d

theorem six_shift (z : Bool) : Uniform M (fun s w e => Sector.six w p k r e 0 θ s z) := by
  have u := triple_stable M h p hk hr
  have v := (u.add ((u.trans (Probe.scale p.m)).const (if z then -1 else 1))).const (2:ℂ)⁻¹
  simpa only [Sector.six,div_eq_inv_mul] using v

theorem six_stable (z : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ w : Cutoffs, -1≤w.b → ∀ e, 0≤e →
      ‖diff e (fun t => Sector.six w p k r t 0 θ s z) M 0‖ ≤ C*((2*e)^M/(-w.b)^12) := by
  obtain ⟨C,n,u⟩ := six_shift M h p hk hr z
  exact ⟨C,n,u.mono (fun _ f w hw e he => f w hw 0 e le_rfl he)⟩

end MWZ.ExchangeDiff
