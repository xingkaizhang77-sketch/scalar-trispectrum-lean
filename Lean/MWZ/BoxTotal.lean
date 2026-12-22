module
public import MWZ.BoxGraphs
/-! The finite-window exchange of the soft reading and the hard integrations
and the subsequent iterated hard reading are separate conclusions. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {w : Cutoffs} {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave} {v : ℝ}

def second (p : Model) (B : ℂ) (K : Mom) (d : Bool) (a : Signs 3) :=
  fun t k => cTerm p B K d a t k - cPath p B K d a t k

theorem second_read {P : Bool → Wave} (h : EOM p g pot f u) (hp : Physical p P)
    (ha : p.α ≠ 0) (hv : v^2=p.m^2) (hk : 0<mag (K 0+K 1))
    (hj : 0<mag (K 1)) (hi : 0<mag (K 0)) (d : Bool) (a : Signs 3) :
    Tendsto (Triad.sample v (total w (second p (f 0) K d a))) pos0
      (𝓝 (∫ t, otherPath p (f 0) K v d a t ∂Window.base (window w) 3)) := by
  obtain ⟨fa,ga,ta⟩ := two (w := w) h hp ha hv hk hj hi d a
  obtain ⟨fb,gb,tb⟩ := first (w := w) h hp ha hv hk hj d a
  have e : ∀ᶠ k in pos0, total w (second p (f 0) K d a) k =
      total w (cTerm p (f 0) K d a) k - total w (cPath p (f 0) K d a) k :=
    (fa.and fb).mono fun _ j => integral_sub j.1 j.2
  have z : Tendsto (fun k => Triad.dilation v*k) pos0 pos0 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto :
        Tendsto (fun k : ℝ => Triad.dilation v*k) pos0 (𝓝 (Triad.dilation v*0)))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_pos (Real.exp_pos _) (mem_Ioi.mp hk)
  have t := ta.sub tb
  rw [← integral_sub ga gb] at t
  apply t.congr'
  filter_upwards [e,z.eventually e] with k ed en
  simp only [Triad.sample,ed,en]
  ring

def allWindows (p : Model) (B : ℂ) : Prop := ∀ (w : Cutoffs) (K : Mom) (v : ℝ), v^2=p.m^2 →
  (∀ a, Commutes w v (dTerm p B K a)) ∧
  (0<mag (K 0+K 1) → ∀ z a, Commutes w v (bTerm p B K z a)) ∧
  (0<mag (K 2) → ∀ s d a, Commutes w v (eTerm p B K s d a)) ∧
  (0<mag (K 0+K 1) → 0<mag (K 1) → 0<mag (K 0) → ∀ d a,
    Commutes w v (cTerm p B K d a) ∧ Commutes w v (cPath p B K d a) ∧
    Tendsto (Triad.sample v (total w (second p B K d a))) pos0
      (𝓝 (∫ t, otherPath p B K v d a t ∂Window.base (window w) 3)))

theorem windows (h : EOM p g pot f u) (hl : 0<p.l) (ha : p.α ≠ 0) : allWindows p (f 0) := by
  obtain ⟨P,hp⟩ := produce p hl
  intro w K v hv
  exact ⟨direct h hp ha hv K,charged h hp ha hv,neutral h hp ha hv,
    fun hk hj hi d a => ⟨two h hp ha hv hk hj hi d a,first h hp ha hv hk hj d a,
      second_read h hp ha hv hk hj hi d a⟩⟩

variable {k₁ k₂ k₃ k₄ : ℝ}
theorem paper (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hl : 0<p.l) (ha : p.α ≠ 0)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    ∃ f v : Wave, EOM p g pot f v ∧
      (∀ t, Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric t) f) ∧
      allWindows p (f 0) ∧ inventory ∧ reversals p (f 0) ∧
      (∃ K, Triplet K (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃)) ∧ K 0+K 1+K 2=0) ∧
      ∀ K, Triplet K (k₁/(k₁+k₂+k₃)) (k₂/(k₁+k₂+k₃)) (k₃/(k₁+k₂+k₃)) →
        Evaluates (Attach.kernels p (f 0) K k₁ k₂ k₃ k₄)
          (TeX.singleFinite p.α p.Λ p.c p.l p.m k₁ k₂ k₃ k₄) := by
  obtain ⟨f,v,h,hv,rest⟩ := Attach.from_action p g pot hg hl ha h₁ h₂ h₃ h₄ ar at' au
  exact ⟨f,v,h,hv,windows h hl ha,rest⟩
end MWZ.Boxes
