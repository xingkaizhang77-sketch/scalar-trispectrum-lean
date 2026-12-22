module
public import MWZ.CutSpecial
/-! Apply the actual finite dilation test to the soft-line replacement
error. Every hard ratio has its own band. No uniform estimate at R=0
is needed when the soft limit is taken first. -/
open Filter Set Clock Clock.Bulk Clock.InIn Clock.Bulk.SK MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late
variable (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)

def gap (X : MWZ.Late.Legs) (s e r : ℝ) (j : ℕ) (h : ℝ) :=
  observation fun w => contracted4 w p p.BG X -
    (Ray.clockIntegral p s (mag X.q) (mag X.s) j h e r + remainder p X s e r j h w)

include pot hg in
theorem gap_eq {X : MWZ.Late.Legs} {s d D r : ℝ}
    (hd : 0 < d) (b : HardBand d D (mom X.p X.q X.r X.s))
    (m : mag (X.p+X.q) = s) (eq : equalPairs X)
    (hs : 0 < s) (hr : 0 < r) (hu : r < 1) (j : ℕ) (e a h : ℝ) :
    gap p X s e r j h a =ᶠ[𝓝[>] 0] treeError p X s a := by
  obtain ⟨_,f,v,A,_,_,_⟩ := certificate p g pot hg
  have E := ((Action.settles A.1 p.scale_pos p.principal A.2.1).2.2.2 A.2.2).1
  have z : f 0 = p.BG := by rw [E]; simp [driven,Model.BG,Model.m]
  let F := fun w => contracted4 w p p.BG X -
    (Ray.clockIntegral p s (mag X.q) (mag X.s) j h e r + remainder p X s e r j h w)
  let G := fun w => dyson4 w p p.BG X - replaced p X s w
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with y hy uy
  change 0 < y at hy
  change y < 1 at uy
  have q : y ≤ y⁻¹ := (le_of_lt uy).trans (one_le_inv₀ hy |>.mpr uy.le)
  have step (t : ℝ) (ht : y ≤ t) : sampleAt F y t = sampleAt G y t := by
    have pos : 0 < y ∧ 0 < t := ⟨hy,hy.trans_le ht⟩
    let w : Cutoffs := ⟨-t,-y,neg_lt_zero.mpr pos.2,neg_lt_zero.mpr pos.1⟩
    have c := contraction A w X
    rw [z] at c
    rw [sampleAt,sampleAt,dite_eq_left pos,dite_eq_left pos]
    change F w = G w
    unfold F G
    rw [c,exact_clock e j h hd b eq m hs hr hu (show w.a ≤ w.b from neg_le_neg ht)]
  change average a y (sampleAt F y) = average a y (sampleAt G y)
  rw [average,average,step _ q]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le q]
  intro t ht
  simp only [step t ht.1]

def admissible (X : ℝ → MWZ.Late.Legs) :=
  ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    HardBand d D (mom (X s).p (X s).q (X s).r (X s).s) ∧
      mag ((X s).p+(X s).q) = s ∧ equalPairs (X s)

def afterTime (X : ℝ → MWZ.Late.Legs) (e r a h : ℝ) (j : ℕ) (s : ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) (gap p (X s) s e r j h a)

include pot hg
theorem gap_bound {X : ℝ → MWZ.Late.Legs} (fit : admissible X)
    {r a : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 < a) (e h : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ z : ℂ,
      Tendsto (gap p (X s) s e r j h a) (𝓝[>] (0:ℝ)) (𝓝 z) ∧ ‖z‖ ≤ C*s^2 := by
  obtain ⟨d,D,hd,hD,b⟩ := fit
  obtain ⟨C,c,t⟩ := averaged_replacement p g pot hg hd hD ha
  refine ⟨C,c,?_⟩
  filter_upwards [b,self_mem_nhdsWithin] with s u hs
  obtain ⟨z,k,m⟩ := t s hs (X s) u.1 u.2.1
  exact ⟨z,k.congr' (gap_eq p g pot hg hd u.1 u.2.1 u.2.2 hs hr hu j e a h).symm,m⟩

theorem gap_limit {X : ℝ → MWZ.Late.Legs} (fit : admissible X)
    {r a : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 < a) (e h : ℝ) (j : ℕ) :
    Tendsto (afterTime p X e r a h j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,t⟩ := gap_bound p g pot hg fit hr hu ha e h j
  have v : Tendsto (fun s : ℝ => C*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).pow 2).const_mul C
  apply squeeze_zero_norm' _ v
  filter_upwards [t] with s u
  obtain ⟨z,k,m⟩ := u
  rw [afterTime,k.limUnder_eq]
  exact m

variable (Y : ℝ → ℝ → MWZ.Late.Legs) (fit : ∀ h, 0 < h → admissible (Y h))
    {r a : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 < a) (e : ℝ) (j : ℕ)
include fit hr hu ha

theorem dilate (d : ℕ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun s => Ordered.test d (fun x => afterTime p (Y x) e r a x j s) h)
      (𝓝[>] 0) (𝓝 0) := by
  induction d generalizing h with
  | zero => exact gap_limit p g pot hg (fit h hh) hr hu ha e h j
  | succ d ih =>
    have t := (ih (mul_pos (by norm_num : (0:ℝ)<2) hh)).sub ((ih hh).const_mul ((2:ℂ)^d))
    rw [mul_zero,sub_zero] at t
    exact t

theorem normalized (w : ℝ) :
    Tendsto (fun h : ℝ => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      Ordered.test (j+5) (fun x => afterTime p (Y x) e r a x j s) h /
        (Ordered.detect (j+5) (Δ (-w)) * (h:ℂ)^Δ (-w)))) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have t := (dilate p g pot hg Y fit hr hu ha e j (j+5) hh).div_const
    (Ordered.detect (j+5) (Δ (-w)) * (h:ℂ)^Δ (-w))
  rw [zero_div] at t
  exact t.limUnder_eq.symm

theorem calibrated (w : ℝ) (A : ℂ) :
    Tendsto (fun h : ℝ =>
      Ordered.amplitude (j+5) (-w) (Ordered.test (j+5) (fun x => A*(x:ℂ)^Δ (-w))) h +
      limUnder (𝓝[>] (0:ℝ)) (fun s =>
        Ordered.amplitude (j+5) (-w) (Ordered.test (j+5)
          (fun x => afterTime p (Y x) e r a x j s)) h)) (𝓝[>] 0) (𝓝 A) := by
  have t := (normalized p g pot hg Y fit hr hu ha e j w).const_add A
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [Ordered.calibration _ _ _ hh]
  rfl
end MWZ.Link
