module
public import Clock.PhysicalHard
public import Clock.ShortSurface
public import Clock.UniformFutureLimit

/-! Combine both ends of the contour after the branch sum. -/
open Complex Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

variable {r m : ℝ} (l p q : ℝ) (V : Vacuum r m)

theorem boundary (hm : m ≠ 0) : Boundary l p q V.kernel := by
  have hu := upper_zero_uniform l p q V hm
  obtain ⟨J,hJ,kJ⟩ := Initial.lower_zero l p q V hm
  have i : ‖(-1:ℂ)‖ = 1 := by simp
  refine ⟨fun e x => 1*0+(-1)*J e x,?_,?_⟩
  · intro e he
    apply (uniform_combine (norm_one (α := ℂ)) i (hu e he) (hJ e he)).congr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha h1 x _
    dsimp only
    rw [obs_combine he ha h1 (regular_upper l p q V.kernel x) (Initial.regular_lower l p q V hm x)]
    exact congrArg (fun F => observation F e a)
      (funext fun c => by rw [split_surface]; ring)
  · simp only [one_mul,neg_mul,zero_add]
    rw [Metric.tendstoUniformlyOn_iff] at kJ ⊢
    intro ε he
    filter_upwards [kJ ε he] with e h x hx
    simpa [dist_eq_norm] using h x hx


/-- The difference-frequency mixed line for a nondegenerate triangle.
No moment estimate or surface condition is required. -/
theorem one_leg {l m p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ht : 2*r < 1) (hm : 0 < m) (hl : m < l) : Result l m p q r :=
  from_surfaces hp hq hr hs ht hm hl fun n hn V =>
    boundary (n*l) p q V (neg_ne_zero.mpr (mul_pos hn hm).ne')

/-- All cyclic routings of (B.14), using the same external normalizations. -/
theorem response_integral {l m r t u : ℝ} (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    (∀ n : ℝ, 0 < n → Evaluates (triangleLine (n*l) (n*m) r t u) (physical l m r t u n)) ∧
    Tendsto (fun n : ℝ => n*(physical l m r t u n/Q (n*l-n*m) r t u)) atTop
      (𝓝 (2*ix (response l m r t u))) :=
  combine hm hl ar.le at'.le au.le
    (one_leg ht hu hr (by linarith) ar hm hl)
    (one_leg hu hr ht (by linarith) at' hm hl)
    (one_leg hr ht hu hs au hm hl)

end Clock.Bulk.SK
