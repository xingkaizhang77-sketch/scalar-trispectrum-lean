module
public import MWZ.SwitchingBounds
/-! Uniform vanishing of the outer switch derivative, with no order imposed on the past cutoff and either switch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (v : ℝ)
def correction (j : Vec) (g : Path w) (e d : ℝ) :=
  (e:ℂ) * trace g a (density p a j e v (wave g p j d a))

variable (h : Allowed θ φ) (hj : 0<mag j)
include h hj in
theorem uniform (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → w.a≤w.b → ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d →
      ‖correction p a v j (curve w θ φ) e d‖ ≤ e*C := by
  obtain ⟨A,hA,P⟩ := Ray.uniform (Action.mu_pos p.principal).ne'
  obtain ⟨D,l,u⟩ := (end_grade h a p hj hA (P hj) B v).close (rates h hj).1
  obtain ⟨L,c,q⟩ := ((liftG (jac_grade h a B)).left
    (body_grade h a p hj hA (P hj) B v)).close (rates h hj).1
  refine ⟨mass B*L+(D+D),add_nonneg (mul_nonneg measureReal_nonneg c) (add_nonneg l l),
    fun w hw le e he d hd => ?_⟩
  subst B
  rw [correction,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg he.1,
    by_parts p a j e v _ _ le (wave_diff _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ he.1
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add
    (u w rfl w.b ⟨le,le_rfl⟩ e he d hd) (u w rfl w.a ⟨le_rfl,le⟩ e he d hd)))
  unfold trace
  rw [← Path.change_var _ _ le]
  exact integral_bound c (fun t ht => q w rfl t ht e he d hd)

include h hj in
theorem vanish {ι : Type*} {l : Filter ι} (B : ℝ) (W : ι → Cutoffs) (E D : ι → ℝ)
    (hW : ∀ᶠ i in l, (W i).b=B ∧ (W i).a≤(W i).b)
    (hD : ∀ᶠ i in l, 0≤D i) (hE : Tendsto E l (𝓝[≥] (0:ℝ))) :
    Tendsto (fun i => correction p a v j (curve (W i) θ φ) (E i) (D i)) l (𝓝 0) := by
  obtain ⟨C,_,s⟩ := uniform p a v h hj B
  have ht := tendsto_nhdsWithin_iff.mp hE
  apply squeeze_zero_norm' _ (by simpa using ht.1.mul_const C : Tendsto (fun i => E i*C) l (𝓝 0))
  filter_upwards [hW,hD,ht.2,ht.1.eventually (gt_mem_nhds zero_lt_one)] with i hw hd lo hi
  exact s (W i) hw.1 hw.2 _ ⟨lo,le_of_lt hi⟩ _ hd
end MWZ.Switching
