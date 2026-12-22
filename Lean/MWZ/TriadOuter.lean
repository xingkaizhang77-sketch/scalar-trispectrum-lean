module
public import MWZ.TriadOrdered
/-! Read the soft coefficient inside the regulated outer time integral,
then remove its closing surface and take the Abel mean in the past. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.External MWZ.Window Clock.Bulk.SK Clock.Bulk.SK.OuterCut
variable {r v : ℝ}
def outerRaw (p : Model) (c : Cutoffs) (D : Kernel r (Δ v)) (F G : Wave) (T y : ℝ) :=
  let w := c.window 0 v
  let U := Bulk.external r (-1) (by norm_num)
  let V := Bulk.external r 1 (by norm_num)
  segment p v true (-T) y (fun t => (-1/(t:ℂ))^3 * U.v t * ordered c.a c.b (forward w D G) F t) -
  segment p v false (-T) y (fun t => (-1/(t:ℂ))^3 * V.v t * ordered c.a c.b (backward w D F) G t)

def over (p : Model) (c : Cutoffs) (V : Vacuum r v) (F G : Wave) :=
  limUnder (𝓝[>] 0) (fun e => ∫ T in Ioi (-c.a),
    weightAt e T * limUnder future (outerRaw p c V.kernel F G T))

variable {p : Model} {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)
  (hv : v^2 = p.m^2) {c : Cutoffs} (hc : c.a ≤ c.b) (V : Vacuum r v)
  {F G : Wave} (hf : Bulk.Reg F) (hg : Bulk.Reg G)

include hp ha hv hc hf hg

lemma raw_eq (T : ℝ) (ht : -c.a ≤ T) :
    ∀ᶠ y in future, outerRaw p c V.kernel F G T y =
      Triad.factor p v * OuterCut.raw c V.kernel F G T y := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds c.hb)] with y hy e
  have a : -T≤y := (neg_le.mp ht).trans (hc.trans (le_of_lt e))
  let w := c.window 0 v
  let u := Bulk.external r (-1) (by norm_num)
  let z := Bulk.external r 1 (by norm_num)
  rw [outerRaw,OuterCut.raw]
  rw [onto hp ha hv true a hy u (time_order c (forward w V.kernel G) hf),
    onto hp ha hv false a hy z (time_order c (backward w V.kernel F) hg),mul_sub]
  rfl

lemma over_eq :
    over p c V F G = Triad.factor p v * Triangle.outerValue c V F G := by
  have hm : 0<p.m := Action.mu_pos p.principal
  have hn : v ≠ 0 := by intro z;rw [z] at hv;nlinarith
  rw [Triangle.outerValue_eq c V _ _ hc hf hg hn]
  obtain ⟨L,u,_,s⟩ := OuterCut.cut c V F G hc hf hg hn
  apply Tendsto.limUnder_eq
  apply (s.const_mul (Triad.factor p v)).congr'
  refine .of_forall fun e => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T ht
  have k := (mem_Ioi.mp ht).le
  have t : Tendsto (outerRaw p c V.kernel F G T) future (𝓝 (Triad.factor p v * L T)) :=
    ((u T k).const_mul (Triad.factor p v)).congr' ((raw_eq hp ha hv hc V hf hg T k).mono fun _ a => a.symm)
  rw [t.limUnder_eq]
  ring
end MWZ.Triad
