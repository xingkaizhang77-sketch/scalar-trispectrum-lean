module
public import MWZ.OrdersCore

open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

abbrev Box := ℝ × ℝ → ℂ
def past (f : Box) (r : ℝ) := limUnder atBot (fun T => f (T,r))
def late (f : Box) (T : ℝ) := limUnder future (fun r => f (T,r))

structure Ends (f : Box) (l : ℂ) : Prop where
  joint : Tendsto f Tilt.ends (𝓝 l)
  early : ∀ᶠ r in future, Tendsto (fun T => f (T,r)) atBot (𝓝 (past f r))
  closing : ∀ᶠ T in atBot, Tendsto (fun r => f (T,r)) future (𝓝 (late f T))

variable {f : Box} {z : ℂ}
lemma Ends.path (h : Ends f z) : Tendsto (fun r => f (diagonal r)) pos0 (𝓝 z) :=
  h.joint.comp diagonal_ends

lemma Ends.toLate (h : Ends f z) : Tendsto (past f) future (𝓝 z) := by
  obtain ⟨g,v,t⟩ := by_joint (h.joint.comp (tendsto_snd.prodMk tendsto_fst))
    (h.early.mono fun _ e => ⟨_,e⟩)
  exact v.congr' (t.mono fun _ e => e.limUnder_eq.symm)

lemma Ends.toEarly (h : Ends f z) : Tendsto (late f) atBot (𝓝 z) := by
  obtain ⟨g,v,t⟩ := by_joint h.joint (h.closing.mono fun _ e => ⟨_,e⟩)
  exact v.congr' (t.mono fun _ e => e.limUnder_eq.symm)

theorem prove {F : Field} {g : Wave} (h : ∀ᶠ e in pos0, Ends (F e) (g e))
    (t : Tendsto g pos0 (𝓝 z))
    (v : Twice future pos0 (fun r e => past (F e) r) z)
    (p : ∀ᶠ r in future, ∀ᶠ e in pos0, Tendsto (fun T => F e (T,r)) atBot (𝓝 (past (F e) r))) :
    Proven F z := by
  refine ⟨⟨_,t,h.mono fun _ u => ⟨_,u.toEarly,u.closing⟩⟩,
    ⟨_,t,h.mono fun _ u => ⟨_,u.toLate,u.early⟩⟩,?_,⟨_,t,h.mono fun _ u => u.joint⟩⟩
  obtain ⟨w,a,b⟩ := v
  exact ⟨w,a,(b.and p).mono fun _ s => ⟨_,s.1,s.2⟩⟩

def integral (W : Wave) (C : Wave) (w : ℝ × ℝ) :=
  (∫ t in w.1..w.2, W t) + C w.2

def Local (W : Wave) := ∀ T r : ℝ, T<0 → r<0 → IntervalIntegrable W volume T r

lemma negBot : ∀ᶠ t in atBot, (t:ℝ) ∈ Iio 0 := eventually_lt_atBot _
lemma negTop : ∀ᶠ t in future, t ∈ Iio 0 := self_mem_nhdsWithin

lemma integral_ends {W C : Wave} (h : Local W) (j : Tendsto (integral W C) Tilt.ends (𝓝 z)) :
    (∀ r : ℝ, r<0 → Tendsto (fun T => integral W C (T,r)) atBot (𝓝 (past (integral W C) r))) ∧
    Ends (integral W C) z := by
  have a (r : ℝ) (hr : r<0) :
      Tendsto (fun T => integral W C (T,r)) atBot (𝓝 (past (integral W C) r)) := by
    obtain ⟨s,g⟩ := exists_of_joint (j.comp (tendsto_snd.prodMk tendsto_fst))
      (f:=fun T => integral W C (T,r)) negBot (negTop.mono fun u hu A hA B hB => by
        simp only [Function.comp_apply,integral]
        rw [← intervalIntegral.integral_add_adjacent_intervals (h A u hA hu) (h u r hu hr),
          ← intervalIntegral.integral_add_adjacent_intervals (h B u hB hu) (h u r hu hr)]
        abel)
    rw [past,g.limUnder_eq]
    exact g
  refine ⟨a,j,negTop.mono fun r hr => a r hr,?_⟩
  filter_upwards [negBot] with T hT
  obtain ⟨s,g⟩ := exists_of_joint j (f:=fun r => integral W C (T,r)) negTop
    (negBot.mono fun t ht A hA B hB => by
      simp only [integral]
      rw [← intervalIntegral.integral_add_adjacent_intervals (h T t hT ht) (h t A ht hA),
        ← intervalIntegral.integral_add_adjacent_intervals (h T t hT ht) (h t B ht hB)]
      abel)
  rw [late,g.limUnder_eq]
  exact g

lemma local_of {W : Wave} (i : IntegrableOn W (Iio 0)) : Local W :=
  fun _ _ ht hr => intervalIntegrable_iff.mpr
    (i.mono_set (uIoc_subset_uIcc.trans (negInterval ht hr)))

lemma plain_ends {W : Wave} (i : IntegrableOn W (Iio 0)) :
    Ends (fun w => ∫ t in w.1..w.2, W t) (∫ t in Iio (0:ℝ), W t) := by
  have eq : integral W (fun _ => 0) = (fun w => ∫ t in w.1..w.2, W t) := by
    funext w; simp [integral]
  rw [←eq]
  exact (integral_ends (local_of i) (by rw [eq];exact ExchangeDirect.release_on i)).2

end MWZ.Orders
