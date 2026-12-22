module
public import MWZ.GeneralMain
public import MWZ.GeneralExample

/-! Two asymmetric paths for end-to-end regression, one at a simultaneous second collapse. -/
open MWZ MWZ.Window MWZ.Spectrum MWZ.General Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General.Regression
def testX (s : ℝ) : Mom := Link.mom ![1,0,0] ![-1,s,0] ![-1,0,s] ![1,-s,-s]
theorem testBoth : General.Path 1 1 testX ∧
    (∀ s, 0<s → mag (testX s 0 + testX s 2) = s) := by
  have pair (s : ℝ) : testX s 0+testX s 1 = ![0,s,0] ∧ testX s 2+testX s 3 = ![0,-s,0] ∧
      testX s 0+testX s 2 = ![0,0,s] := by
    refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [testX,Link.mom]
  have m (j : ℕ) : Tendsto (fun s => mag (testX s j)) pos0 (𝓝 1) := by
    have c : Continuous (fun s => testX s j) := by
      apply continuous_pi
      intro n
      rcases j with (_|_|_|_) <;> fin_cases n <;> simp [testX,Link.mom] <;> fun_prop
    have z : mag (testX 0 j) = 1 := by
      rcases j with (_|_|_|_) <;> norm_num [testX,Link.mom,mag,scalar,Fin.sum_univ_succ]
    exact z ▸ ((ExchangeBox.vector_cont.comp c).continuousAt.tendsto.mono_left
      (show pos0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds))
  refine ⟨⟨?_,(m 0).add (m 1),(m 2).add (m 3)⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [(pair s).1,(pair s).2.1]
    constructor
    · ext n
      fin_cases n <;> simp
    · simp [mag,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq (mem_Ioi.mp hs).le]
  intro s hs
  rw [(pair s).2.2]
  simp [mag,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq hs.le]

/-- In this case even the two hard sums change with the soft parameter. -/
def data : Central.Data :=
  ⟨1,1,1/10,1,1,1,1/10,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem both (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) (hl : 0<p.l) :
    Result p 1 1 Example.X ∧ Result p 1 1 testX ∧
    (∀ᶠ q in pos0, Recovery p (Example.X q) q ∧ Recovery p (testX q) q) ∧
    PairSelection Example.X ∧ PairSelection testX ∧
    (∀ q, 0<q → mag (testX q 0 + testX q 2) = q) ∧
    ∀ q, 0<q → q<1 → mag (Example.X q 1) < mag (Example.X q 0) ∧
      mag (Example.X q 2) < mag (Example.X q 3) ∧
      scalar (Example.transverse (Example.X q 0)) (Example.transverse (Example.X q 2)) = 9/35 := by
  have v := (General.main data p g pot hg ha hl).1
  obtain ⟨a,b⟩ := v.projected _ Example.path
  obtain ⟨c,d⟩ := v.projected _ testBoth.1
  exact ⟨v.paths.anyCollapsed _ Example.path,v.paths.anyCollapsed _ testBoth.1,
    b.and d,a,c,testBoth.2,fun _ => Example.asymmetric⟩

/-- The finite result still applies on the coincident-frequency locus. -/
def coincident : Model := ⟨-1,2,1,1,1+9/4,by norm_num,by norm_num⟩

theorem threshold (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    coincident.m=coincident.l ∧
    Tendsto (fun q => read coincident (Example.X q) q - actual coincident (Example.X q) q)
      pos0 (𝓝 0) := by
  refine ⟨?_,(both coincident g pot hg (by simp [coincident]) (by simp [coincident])).1.varying⟩
  norm_num [coincident,Model.m,Action.mu]

end MWZ.General.Regression
