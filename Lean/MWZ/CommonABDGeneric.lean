module
public import MWZ.CommonABDLine
/-! The ordered inner response on the two BD branches and the actual
fixed-surface real response coincide, in either charge orientation.
The statement applies also to the soft mixed insertion and to its
centered observable before letting b approach zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC
open MWZ.BDOrderA.Native (lifting lineFn line_grade)
open MWZ.LogPlane
variable {p : Model} {P : Bool → Wave} {j : Vec} {x b : ℝ} {a q : Bool}

theorem common_line (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) (q a : Bool) :
    ∀ᶠ θ in pos0, ∀ b<0,
      (∀ z, Tendsto (fun T => directLine p (mag j) q a θ T b z)
        atBot (𝓝 (corner p (mag j) q a b z))) ∧
      Grade a (corner p (mag j) q a b) 0 ∧
      ∀ x≤b, Tendsto (fun T => Tilt.sampled (fun w => lineAt w p j q a x) (T,b))
        atBot (𝓝 (corner p (mag j) q a b (LogPlane.edge x))) := by
  have g := lifting (line_grade hj q a hp ha)
  filter_upwards [corner_limit p hj q a] with θ y
  intro b hb
  refine ⟨y b,?_⟩
  rw [corner_identity hp ha hj q a hb]
  refine ⟨g.grade.sub ((small_mode p a hj).grade.scale _),?_⟩
  intro x hx
  dsimp only
  rw [g.real _ (hx.trans_lt hb),(small_mode p a hj).real _ (hx.trans_lt hb)]
  exact line_at hp hj q a hx hb

theorem mixed_line (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ b<0, ∀ x≤b,
    (Tendsto (fun T =>
        (directLine p (mag j) false a θ T b (LogPlane.edge x) - particular p (mag j) x) /
        softScale p (mag j) / pref p) atBot (𝓝 (CommonBC.centeredAt p j a b x))) ∧
    (Tendsto (fun T => directLine p (mag j) true a θ T b (LogPlane.edge x)) atBot
       (𝓝 (CommonBC.reversedAt p j a b x))) := by
  filter_upwards [common_line hp ha hj false a,common_line hp ha hj true a] with θ h k
  intro b hb x hx
  obtain ⟨d,_,f⟩ := h b hb
  obtain ⟨r,_,g⟩ := k b hb
  rw [CommonBC.centeredAt,CommonBC.finite,(f x hx).limUnder_eq,
    CommonBC.reversedAt,(g x hx).limUnder_eq]
  exact ⟨(((d (LogPlane.edge x)).sub_const _).div_const _).div_const _, r (LogPlane.edge x)⟩
end MWZ.CommonA
