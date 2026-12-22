module
public import MWZ.CommonABDError
/-! For each moving arm the factor multiplying the common-surface
tail has a past boundary value at zero switch, even at fixed upper
endpoint. This gives the third order as well as the joint real ends. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC
open MWZ.BDOrderA.Native (times nested_rel)
open MWZ.Orders (Ends Twice Three Proven)
variable {p : Model} {P : Bool → Wave} {i j : Vec} {v b T e : ℝ} {a q : Bool}
set_option maxHeartbeats 600000

def extraReal (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field :=
  fun e w => defect p (mag j) q a w.2 * ∫ x in w.1..w.2, damping e (-x) * extra p i j a v x

theorem extra_rel (p : Model) (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Rel (extraReal p i j q a v) (extraRay p i j q a v) :=
  times (BDOrderBC.constant (defect p (mag j) q a))
    ((witness_kind p hi hj a v).rel (neg_lt_zero.mpr hi))

lemma via_arc {F G : Orders.Field} {z : ℂ} (h : Rel F G) (k : BDOrderBC.BD G z) :
    Three future pos0 atBot (fun b e T => F e (T,b)) z := by
  obtain ⟨θ,r,L,l,d⟩ := (h.and k).exists
  refine ⟨L,l,?_⟩
  filter_upwards [d,Orders.negTop] with b t hb
  obtain ⟨w,p,j⟩ := r b hb
  rw [←tendsto_nhds_unique j t]
  exact p

private lemma endval {V : Wave} {x : ℂ} {f : Filter ℝ} [f.NeBot]
    (h : Tendsto V f (𝓝 x)) : Tendsto V f (𝓝 (limUnder f V)) := by
  rw [h.limUnder_eq]; exact h

lemma extra_ends (p : Model) (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) (he : 0<e) :
    Ends (extraReal p i j q a v e) 0 := by
  have g : IntegrableOn (fun x => damping e (-x)*extra p i j a v x) (Iio 0) := by
    simp_rw [← kernel_eq]
    exact kernel_int p hi hj a v he
  have t := Orders.plain_ends g
  have d := defect_zero p hj q a
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_mul] using!
      (d.comp (show Tendsto Prod.snd Tilt.ends future from tendsto_snd)).mul t.joint
  · filter_upwards [t.early] with b k
    exact endval (k.const_mul (defect p (mag j) q a b))
  · filter_upwards [t.closing] with T y using endval (d.mul y)

theorem extra_real_zero (p : Model) (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Proven (extraReal p i j q a v) 0 := by
  have h : ∀ᶠ e in pos0, Ends (extraReal p i j q a v e) 0 :=
    Eventually.mono self_mem_nhdsWithin fun _ he => extra_ends p hi hj q a v he
  exact ⟨⟨fun _ => 0,tendsto_const_nhds,h.mono fun _ u => ⟨_,u.toEarly,u.closing⟩⟩,
    ⟨fun _ => 0,tendsto_const_nhds,h.mono fun _ u => ⟨_,u.toLate,u.early⟩⟩,
    via_arc (extra_rel p hi hj q a v) (extra_zero p hi hj q a v),
    ⟨fun _ => 0,tendsto_const_nhds,h.mono fun _ u => u.joint⟩⟩

theorem split (hp : Physical p P) (hi : 0<mag i) (hj : 0<mag j)
    (l : General.integrals p i j q a v) (he : 0<e) (hT : T≤b) (hb : b<0) :
    CommonOuter.cut (live p i j q a v) e (T,b) =
      Orders.A.mixed p i j q a v e (T,b) - extraReal p i j q a v e (T,b) := by
  change (∫ x in T..b, live p i j q a v e b x) =
    (∫ x in T..b, General.innerDone p i j q a v e x) -
      defect p (mag j) q a b * (∫ x in T..b, damping e (-x)*extra p i j a v x)
  simp_rw [←kernel_eq]
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (Orders.local_of (l.2 _ he) T b (hT.trans_lt hb) hb)
      ((Orders.local_of (kernel_int p hi hj a v he) T b (hT.trans_lt hb) hb).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hT] at hx
  exact surface_eq hp hj i q a v e hx.2 hb

theorem live_rel (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (l : General.integrals p i j q a v) :
    Rel (CommonOuter.cut (live p i j q a v)) (ray p i j q a v) := by
  have n := BDOrderA.Native.minus (nested_rel hi hj q a v hp ha) (extra_rel p hi hj q a v)
  filter_upwards [n,ray_eq hp ha hi hj q a v] with θ d c
  intro b hb
  obtain ⟨x,⟨L,w,m⟩,j⟩ := d b hb
  refine ⟨x,⟨L,w,?_⟩,j.congr fun T => (c b hb T).symm⟩
  filter_upwards [m,self_mem_nhdsWithin] with e z he
  exact z.congr' ((eventually_le_atBot b).mono fun T ht => (split hp hi hj l he ht hb).symm)

end MWZ.CommonA
