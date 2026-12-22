module
public import MWZ.BoxLimit
/-! Integrable majorant for the soft line after subtracting its particular term. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad Clock.Bulk.SoftRetarded
variable {w : Cutoffs} {p : Model} {P : Bool → Wave} {n : ℕ}

lemma negative {t : Times n} (ht : t ∈ box w n) (i : Fin n) : t i<0 :=
  (Dyson.conformal w).negative _ (ht i (mem_univ i))

lemma compose {f : Wave} (hf : Bulk.Reg f) (i : Fin n) :
    ContinuousOn (fun t => f (t i)) (box w n) :=
  hf.comp (continuous_apply i).continuousOn (fun _ ht => negative ht i)

lemma times_power (i : Fin n) (s : ℂ) : Bound w (fun t _ => Bulk.power s (t i)) :=
  fixed (compose (fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt) i)

lemma harmonic (i : Fin n) (p : Model) (v : ℝ) : Bound w (fun t k =>
    tone v k * (Triad.factor p v * Bulk.power (Δ v) (t i))) := by
  have z : Bound w (fun (_ : Times n) k => tone v k) := by
    refine ⟨1,one_pos.le,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact ⟨continuousOn_const,fun _ _ => (amp_unit v hk).le⟩
  exact z.mul ((fixed (continuousOn_const (c := Triad.factor p v))).mul (times_power i (Δ v)))

lemma soft (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (i : Fin n) :
    Bound w (fun t => centered p b (t i)) := by
  obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth b) (hp.asymptote b)
  have r : Bound w (fun t k => gap p.l p.m p.c (P b) (k*t i)) := by
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    have e : ∀ t ∈ box w n, k*t i<0 := fun _ ht => mul_neg_of_pos_of_neg hk (negative ht i)
    exact ⟨(gap_cont p.l p.m p.c (hp.growth b).1).comp
      (continuous_const.mul (continuous_apply i)).continuousOn (fun t ht => e t ht),
      fun t ht => (h _ (e t ht)).trans (le_max_left _ _)⟩
  apply (((harmonic i p p.m).add (harmonic i p (-p.m))).add ((times_power i (3/2)).mul r)).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  rw [resolve hp ha (rfl : p.m^2=p.m^2) b (negative ht i) hk,softError_eq _ _ _ _ hk (negative ht i)]

def peeled (p : Model) (W : Times n → Attach.Family) (L : Times n → Wave) :=
  fun t => Attach.extract p (W t) (L t)

lemma peel (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (i : Fin n)
    {A : Times n → ℂ} (hA : ContinuousOn A (box w n)) {W : Times n → Attach.Family}
    (eq : ∀ t, ∀ k : ℝ, 0<k → ∀ u, W t k u = A t * Attach.endline p b (t i) k u) :
    Bound w (peeled p W (fun t _ => A t * Attach.initial p b (t i))) := by
  have := path_limit.neBot
  apply ((fixed hA).mul (soft hp ha b i)).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  have z := ((Attach.ends hp (negative ht i) hk b).const_mul (A t)).congr
    (fun u => (eq t k hk u).symm)
  rw [peeled,Attach.extract,z.limUnder_eq]
  simp only [Attach.initial,centered,physical,show Attach.endline p b (t i) k = (fun u => lineAt u p (ray k) false b (t i)) from rfl]
  ring
end MWZ.Boxes
