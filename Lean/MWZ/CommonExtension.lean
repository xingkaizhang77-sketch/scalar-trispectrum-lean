module
public import MWZ.CommonEnd
public import MWZ.CommonBCAnchorUnique
/-! The choice of a holomorphic extension cannot select a different
boundary value. The interior response retains the same b in both
orientations. In particular the charged extension equals the explicitly
ordered contour response before the outer time integral is taken. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonEnd
open MWZ.Window MWZ.Spectrum MWZ.CommonOuter MWZ.CommonTransport
open MWZ.CommonBC MWZ.BoundaryAgreement MWZ.BDOrderBC
open MWZ.Attach (cycle)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSingle (total)
open MWZ.ExchangeSqueezed (Moving)
set_option maxHeartbeats 1400000

open MWZ.External MWZ.ExchangeCharged Clock.Bulk.SoftRetarded

def Fits (a : Bool) (U : Kernel) : Prop :=
  ∀ b<0, Differentiable ℂ (extension a U b) ∧
    (∀ e>0, ∀ x≤b, U e b x = damping e (-x) * extension a U b (LogPlane.edge x)) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ e>0, ∀ x≤b, U e b x = damping e (-x) * F (LogPlane.edge x)) → extension a U b = F

lemma fits {a : Bool} {U : Kernel} (s : CommonRay.Has a U) : Fits a U := by
  intro b hb
  obtain ⟨d,h⟩ := CommonTransport.trace s hb
  exact ⟨d,h,fun _ u v => CommonRay.edge_unique hb d u fun e he x hx =>
    (h e he x hx).symm.trans (v e he x hx)⟩

def Lines (p : Model) :=
  ∀ j : Vec, 0<mag j → ∀ a, ∀ᶠ θ in pos0, ∀ b<0, ∀ x≤b,
    (Tendsto (fun T =>
        (CommonA.directLine p (mag j) false a θ T b (LogPlane.edge x) - particular p (mag j) x) /
        softScale p (mag j) / pref p) atBot (𝓝 (centeredAt p j a b x))) ∧
    (Tendsto (fun T => CommonA.directLine p (mag j) true a θ T b (LogPlane.edge x)) atBot
       (𝓝 (reversedAt p j a b x)))

structure BranchB (p : Model) (K : Mom) (q : ℝ) : Prop where
  direct : ∀ a, Fits a (directLine p (Triad.ray q) (fun d => lightD p d K) a)
  mixed : ∀ a, Fits a (commonE p K a q)
  charged : ∀ o a, Fits a (commonCurrent p K q o a)
  ordered : ∀ o a b, b<0 →
    extension a (commonCurrent p K q o a) b = CommonRay.native p K q o a b

structure BranchC (p : Model) (i j s : ℝ → Vec) (q : ℝ) : Prop where
  direct : ∀ a, Fits a (directLine p (s q) (fun d => lightC p d (i q) (j q)) a)
  gradient : ∀ a, Fits a (commonG p i j s a q)
  mixed : ∀ a, Fits a (commonU p i j s a q)

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave} {K : Mom}
    {R q : ℝ} {i j s : ℝ → Vec}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)

include h hp ha
theorem branchB (l : OpenLegs K q) (hq : 0<q) : BranchB p K q := by
  have c (o a) := fits (CommonRay.current hp ha l hq o a)
  refine ⟨?_,fun a => fits (CommonRay.rayE h hp ha l hq a),c,?_⟩
  · intro a
    obtain ⟨_,v,n⟩ := lampD p a l
    exact fits (direct_has hp ha (show 0<mag (Triad.ray q) by rwa [Triad.radial hq]) v n)
  · intro o a b hb
    exact (c o a b hb).2.2 _ (CommonRay.native_diff hp ha l hq o a hb)
      (fun e _ _ hx => CommonRay.native_real hp ha l hq o a e hx hb)

theorem branchC (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    BranchC p i j s q := by
  refine ⟨?_,fun a => fits (CommonRay.rayG h hp ha c hq hi hj a),
    fun a => fits (CommonRay.rayU h hp ha c hq hi hj a)⟩
  intro a
  obtain ⟨_,v,n⟩ := lampC p a hi hj
  exact fits (direct_has hp ha (show 0<mag (s q) by rwa [c.radial q hq]) v n)

end MWZ.CommonEnd
