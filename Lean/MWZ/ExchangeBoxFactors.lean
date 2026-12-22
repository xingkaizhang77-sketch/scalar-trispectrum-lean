module
public import MWZ.ExchangeBoxBase

/-! Polynomial control for the *actual* soft line and the shifted massive
line in the second Wick contraction. The bounds hold at every negative
hard time, including the diagonal of the two time orderings. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Span MWZ.Attach
open Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {n : ℕ} {K : Mom}

lemma times_power (i : Fin n) (v : ℝ) : Major (fun t _ => Bulk.power (Δ v) (t i)) :=
  fixed (fun _ => Boxes.compose (fun t ht =>
    (power_deriv _ t ht).continuousAt.continuousWithinAt) i) (Spectrum.power i v)

lemma harmonic (i : Fin n) (p : Model) (v : ℝ) : Major (fun t k =>
    tone v k * (Triad.factor p v * Bulk.power (Δ v) (t i))) := by
  have z : Major (fun (_ : Times n) k => tone v k) := by
    refine ⟨1,0,one_pos.le,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact ⟨fun _ => continuousOn_const,fun _ _ _ _ => by rw [pow_zero,mul_one];exact (amp_unit v hk).le⟩
  exact z.mul ((fixed (fun _ => continuousOn_const)
    (Uniform.const (Triad.factor p v))).mul (times_power i v))

lemma soft (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (i : Fin n) :
    Major (fun t => centered p b (t i)) := by
  obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth b) (hp.asymptote b)
  have r : Major (fun t k => gap p.l p.m p.c (P b) (k*t i)) := by
    refine ⟨max C 0,0,le_max_right _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    refine ⟨fun _ => (gap_cont p.l p.m p.c (hp.growth b).1).comp
      (continuous_const.mul (continuous_apply i)).continuousOn
      (fun _ ht => mul_neg_of_pos_of_neg hk (Boxes.negative ht i)),?_⟩
    intro t a ha ht
    rw [pow_zero,mul_one]
    exact (h _ (mul_neg_of_pos_of_neg (mem_Ioi.mp hk) (inside ha ht i).2)).trans (le_max_left _ _)
  have scale : Major (fun t _ => Bulk.power (3/2) (t i)) := by
    simpa [Δ,ix] using times_power i 0
  apply (((harmonic i p p.m).add (harmonic i p (-p.m))).add (scale.mul r)).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  rw [resolve hp ha (rfl : p.m^2=p.m^2) b (ht i) hk,softError_eq _ _ _ _ hk (ht i)]

lemma peel (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (i : Fin n)
    {A : Times n → ℂ} (hA : ∀ w, ContinuousOn A (box w n)) (uA : Uniform A)
    {W : Times n → Attach.Family}
    (eq : ∀ t, ∀ k : ℝ, 0<k → ∀ u, W t k u = A t * Attach.endline p b (t i) k u) :
    Major (Boxes.peeled p W (fun t _ => A t * Attach.initial p b (t i))) := by
  have := path_limit.neBot
  apply ((fixed hA uA).mul (soft hp ha b i)).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  have z := ((Attach.ends hp (ht i) hk b).const_mul (A t)).congr
    (fun u => (eq t k hk u).symm)
  rw [Boxes.peeled,Attach.extract,z.limUnder_eq]
  simp only [Attach.initial,centered,Triad.physical,
    show Attach.endline p b (t i) k = (fun u => lineAt u p (ray k) false b (t i)) from rfl]
  ring

open MWZ.Window.Late

lemma massive (p : Model) (a : Signs n) (r s : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Vec), 0 < mag j → ∀ t, ∀ b : ℝ, b < 0 → t ∈ region b n →
      ‖Window.prop p j a t r s‖ ≤ C * rad t ^ 3 := by
  obtain ⟨Q⟩ := available p
  refine ⟨Q.v^2,by positivity,fun j hj y b hb hy => ?_⟩
  have l := pos y
  have i := inside hb hy r
  have k := inside hb hy s
  apply (all_hard Q.h Q.hv l _ hj _ i _ k (a r) (a s)).trans
  rw [mul_comm (Q.v^2)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l k.2).le (ru l k))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l i.2).le (ru l i)))

lemma static (p : Model) {j : Vec} (hj : 0 < mag j) (a : Signs n) (i l : Fin n) :
    Uniform (fun t => Window.prop p j a t i l) := by
  obtain ⟨c,hc,u⟩ := massive p a i l
  exact ⟨c,3,hc,u j hj⟩

lemma moving (p : Model) {j : Vec} (hj : 0<mag j) (a : Signs n) (i l : Fin n) :
    Major (fun t k => Window.prop p (j+ray k) a t i l) := by
  obtain ⟨c,hc,u⟩ := massive p a i l
  refine ⟨c,3,hc,?_⟩
  filter_upwards [(shifted j).eventually (lt_mem_nhds hj)] with k hk
  exact ⟨fun _ => Boxes.massive p hk a i l,u _ hk⟩

end MWZ.ExchangeBox
