module
public import MWZ.RayZero
/-! Remove the past boundary and *all* real switching before the soft
limit, on the two physical BD rays. The closing surface is still fixed.
Real switched quantities enter only in the proof. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Exchange
open MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
variable (w : Cutoffs) {θ : ℝ} (h : Allowed θ θ) (p : Model)
    {k r s : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (u : Bool)

def physical (w : Cutoffs) (θ : ℝ) (p : Model) (k r : ℝ) (u : Bool) (s : ℝ) :=
  six w p k r 0 0 θ s u

def baseTerm (w : Cutoffs) (p : Model) (k r : ℝ) (u : Bool) (s : ℝ) :=
  limUnder pos0 (fun e => target w p k r e 0 s u)

include h hk hr

/-- All six samples use the full propagators at their actual nonzero
momenta. This statement precedes every approximation. -/
theorem physical_past :
    ∀ᶠ s in pos0, Tendsto (fun x =>
      (group w θ p k r s 0 x + (if u then -1 else 1) *
        group w θ p k r (Moving.shift p.m s) 0 x)/2) atBot
        (𝓝 (physical w θ p k r u s)) := by
  have j := first_three w h p hk hr (le_refl 0)
  filter_upwards [j,(Probe.scale p.m).eventually j] with s a b
  exact (a.add (b.const_mul (if u then (-1:ℂ) else 1))).div_const 2

include hs in
/-- Auxiliary real comparison at fixed positive damping and any fixed
positive hard ratio, including equal sides. -/
lemma compare_phase {e : ℝ} (he : 0<e) (hd : e ≤ 1) :
    Tendsto (fun n => six w p k r e 0 θ (shrink p.m s n) u)
      atTop (𝓝 (target w p k r e 0 s u)) := by
  have t := shrinking p.m (Action.mu_pos p.principal) hs
  have d : Tendsto (fun i => Tilt.rate (shrink p.m s i) e) atTop (𝓝 0) := by
    simpa only [Tilt.rate,zero_pow (by decide : 2 ≠ 0),zero_div] using
      ((t.mono_right nhdsWithin_le_nhds).pow 2).div_const (e^23)
  have v := extraction p t (E := fun _ => e) (.of_forall fun _ => ⟨he,hd⟩) d
    (J := fun _ => 0) (.of_forall fun _ => le_rfl) hk hr u (fun _ => w)
    (θ := fun _ => θ) (by
      filter_upwards [t.eventually (six_eq w p hk hr)] with i hi
      exact funext (hi h he le_rfl))
  rw [← tendsto_sub_nhds_zero_iff]
  refine v.congr' (.of_forall fun i => ?_)
  simp only [target,turns p _ u hs i]

/-- An estimate valid for the entire punctured soft interval passes to
its leading term by taking phase-preserving subsequences. -/
lemma transfer :
    ∃ C : ℝ, 0≤C ∧
    (∀ᶠ s in pos0, ∀ e : ℝ, 0<e → ‖six w p k r e 0 θ s u -
      physical w θ p k r u s‖ ≤ C*e) ∧
    ∀ s : ℝ, 0<s →
      Tendsto (fun e => target w p k r e 0 s u) pos0 (𝓝 (baseTerm w p k r u s)) ∧
      ∀ e : ℝ, 0<e → e ≤ 1 → ‖target w p k r e 0 s u - baseTerm w p k r u s‖ ≤ C*e := by
  obtain ⟨C,n,b⟩ := six_stable w h p hk hr u
  have m : ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → ‖six w p k r e 0 θ s u -
      physical w θ p k r u s‖ ≤ C*e := by
    filter_upwards [b] with s hs
    intro e he
    simpa only [physical,gap,sub_zero,abs_of_pos he,abs_zero,add_zero] using
      hs he.le (le_refl 0) (le_refl 0) (le_refl 0)
  refine ⟨C,n,m,fun s hs => ?_⟩
  let F := fun e => target w p k r e 0 s u
  have a : ∀ e : ℝ, 0<e → e≤1 → ∀ d : ℝ, 0<d → d≤1 →
      ‖F e - F d‖ ≤ C * |e-d| := by
    intro e he le d hd ld
    apply le_of_tendsto ((compare_phase w h p hk hr hs u he le).sub
      (compare_phase w h p hk hr hs u hd ld)).norm
    filter_upwards [(shrinking p.m (Action.mu_pos p.principal) hs).eventually b] with i hi
    simpa only [gap,sub_self,abs_zero,add_zero] using hi he.le (le_refl 0) hd.le (le_refl 0)
  have q : Cauchy (map F pos0) := by
    have ll : Tendsto (fun e : ℝ => C*e) pos0 (𝓝 0) := by
      simpa using (show Tendsto (fun e : ℝ => e) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul C
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let T := {e : ℝ | (0<e ∧ e≤1) ∧ C*e < ε/2}
    have t : T ∈ pos0 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos,ll.eventually (gt_mem_nhds (half_pos hε))]
        with x hx hx' using ⟨⟨hx.1,hx.2.le⟩,hx'⟩
    refine ⟨F '' T,image_mem_map t,?_⟩
    rintro _ ⟨e,⟨⟨he,le⟩,h₁⟩,rfl⟩ _ ⟨d,⟨⟨hd,ld⟩,h₂⟩,rfl⟩
    rw [dist_eq_norm]
    refine (a e he le d hd ld).trans_lt ?_
    have u' : |e-d| ≤ e+d := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul_of_nonneg_left u' n).trans_lt (by linarith)
  obtain ⟨x,hx⟩ := cauchy_iff_exists_le_nhds.mp q
  have l : Tendsto F pos0 (𝓝 x) := hx
  have v : Tendsto F pos0 (𝓝 (baseTerm w p k r u s)) := by
    change Tendsto F pos0 (𝓝 (limUnder pos0 F))
    rw [l.limUnder_eq]
    exact l
  refine ⟨v,fun e he le => ?_⟩
  apply le_of_tendsto (v.const_sub (F e)).norm
  filter_upwards [Ioo_mem_nhdsGT he,Ioo_mem_nhdsGT one_pos] with d hd h₁
  apply (a e he le _ hd.1 h₁.2.le).trans
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (sub_pos.mpr hd.2)];linarith [hd.1]) n

/-- No discrete phase path or hard-scale hierarchy in the conclusion.
The full past integral exists at each small nonzero soft momentum. -/
theorem past_first :
    Tendsto (fun s => physical w θ p k r u s - baseTerm w p k r u s) pos0 (𝓝 0) := by
  obtain ⟨C,_,a,b⟩ := transfer w h p hk hr u
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have l : Tendsto (fun e : ℝ => C*e) pos0 (𝓝 0) := by
    simpa using (show Tendsto (fun e : ℝ => e) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  obtain ⟨e,he,small⟩ := ((show ∀ᶠ e in pos0, e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
    (l.eventually (gt_mem_nhds (by positivity : 0<ε/3)))).exists
  have d : Tendsto (fun s => Tilt.rate s e) pos0 (𝓝 0) := by
    simpa only [Tilt.rate,zero_pow (by decide : 2 ≠ 0),zero_div] using
      ((show Tendsto (fun s : ℝ => s) pos0 (𝓝 0) from nhdsWithin_le_nhds).pow 2).div_const (e^23)
  have z := extraction p (S := id) tendsto_id (E := fun _ => e)
    (.of_forall fun _ => ⟨he.1,he.2.le⟩) d (J := fun _ => 0)
    (.of_forall fun _ => le_rfl) hk hr u (fun _ => w) (θ := fun _ => θ) (by
      filter_upwards [six_eq w p hk hr] with s hi using funext (hi h he.1 le_rfl))
  filter_upwards [a,self_mem_nhdsWithin,Metric.tendsto_nhds.mp z (ε/3) (by positivity)] with s hs hs' hz
  rw [dist_zero_right] at hz ⊢
  have e₁ := hs e he.1
  rw [norm_sub_rev] at e₁
  have e₂ := (b s hs').2 e he.1 he.2.le
  have e₃ := norm_add_le (physical w θ p k r u s - six w p k r e 0 θ s u)
    (six w p k r e 0 θ s u - target w p k r e 0 s u)
  rw [sub_add_sub_cancel] at e₃
  have e₄ := norm_add_le (physical w θ p k r u s - target w p k r e 0 s u)
    (target w p k r e 0 s u - baseTerm w p k r u s)
  rw [sub_add_sub_cancel] at e₄
  change ‖six w p k r e 0 θ s u - target w p k r e 0 s u‖ < ε/3 at hz
  change C*e < ε/3 at small
  linarith
end MWZ.Exchange
