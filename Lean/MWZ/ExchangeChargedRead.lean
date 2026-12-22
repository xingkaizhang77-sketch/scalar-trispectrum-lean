module
public import MWZ.ExchangeChargedTransport
/-! Physical charged-vertex limit at nonzero soft momentum. First
remove the real past switch in both ordered portions of the SK sum.
The two resulting formulas differ only by a shift of matching time. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel
variable {p : Model} {k x : ℝ} {a : Bool} {M : Bool → Wave}

lemma release (hx : x<0) (l : IntegrableOn
      (gapWave (leftMode p a k) (M a) (M (!a))) (Ioc x 0))
    (s : ∀ e : ℝ, 0<e → IntegrableOn (fun y => damping e |y| *
      density (rightMode p a k) (M a) y) (Iic x))
    (t : ∀ e : ℝ, 0<e → IntegrableOn (fun y => damping e |y| *
      density (leftMode p a k) (M (!a)) y) (Iic x))
    (u : Tendsto (weighted (rightMode p a k) (M a) x) pos0
      (𝓝 (primi (rightMode p a k) (M a) x)))
    (v : Tendsto (weighted (leftMode p a k) (M (!a)) x) pos0
      (𝓝 (primi (leftMode p a k) (M (!a)) x))) :
    (∀ e : ℝ, 0<e → IntegrableOn (fun y => damping e |y| * (vertex p k a x M y /
      (y:ℂ)^4)) (Iic 0)) ∧
    Tendsto (read p k a x M) pos0 (𝓝 (hard p k a M x)) ∧
    hard p k a M x =
      leftMode p a k x * primi (rightMode p a k) (M a) x +
      rightMode p a k x * (span (leftMode p a k) (M a) (M (!a)) x -
        primi (leftMode p a k) (M (!a)) x) := by
  let d (e y : ℝ) := damping e |y| * (vertex p k a x M y / (y:ℂ)^4)
  let U := leftMode p a k
  let V := rightMode p a k
  have r (e : ℝ) :
      (fun y => U x * (damping e |y| * density V (M a) y) -
        V x * (damping e |y| * density U (M (!a)) y)) =ᵐ[volume.restrict (Iic x)] d e := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    unfold d
    rw [vertex_before p k a x M hy]
    unfold U V; ring
  have g (e : ℝ) :
      (fun y => V x * (damping e |y| * gapWave U (M a) (M (!a)) y)) =ᵐ[volume.restrict (Ioc x 0)] d e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    unfold d
    rw [vertex_after p k a x M hy.1]
    unfold U V; ring
  have i e he := (((s e he).const_mul (U x)).sub ((t e he).const_mul (V x))).congr (r e)
  have j e he := ((weighted_int l he).const_mul (V x)).congr (g e)
  have w := (u.const_mul (U x)).add (((weighted_zero l).sub v).const_mul (V x))
  have b : Tendsto (read p k a x M) pos0
      (𝓝 (U x * primi V (M a) x + V x * (span U (M a) (M (!a)) x - primi U (M (!a)) x))) := by
    apply w.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    change _ = ∫ y in Iic 0, d e y
    rw [← Iic_union_Ioc_eq_Iic hx.le,setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (i e he) (j e he),← integral_congr_ae (r e),← integral_congr_ae (g e),
      integral_sub ((s e he).const_mul (U x)) ((t e he).const_mul (V x)),
      integral_const_mul,integral_const_mul,integral_const_mul]
    unfold weighted U V
    ring
  refine ⟨fun e he => ?_,by rw [hard,b.limUnder_eq];exact b,b.limUnder_eq⟩
  rw [← Iic_union_Ioc_eq_Iic hx.le]
  exact IntegrableOn.union (i e he) (j e he)
end MWZ.ExchangeCharged
