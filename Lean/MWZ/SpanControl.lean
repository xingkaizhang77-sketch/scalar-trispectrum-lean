module
public import MWZ.MeanTotal
/-! The first time can range over the whole strip, including times
of order one in the earlier units while the closing surface moves. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Trace
variable {a v : ℝ}

def strip (a : ℝ) := 𝓟 (Ico a (0:ℝ)) ×ˢ future
abbrev Bd (a : ℝ) (F : ℝ × ℝ → ℂ) := F =O[strip a] fun _ => (1:ℝ)
lemma fst : ∀ᶠ z in strip a, z.1 ∈ Ico a 0 :=
  (show Tendsto Prod.fst (strip a) (𝓟 (Ico a 0)) from tendsto_fst).eventually
    (eventually_mem_set.mpr (mem_principal_self _))
lemma snd : Tendsto Prod.snd (strip a) future := tendsto_snd

lemma moving {F : Wave} (ha : a < 0) (hi : IntervalIntegrable F volume a 0) :
    Bd a (fun z => ∫ t in z.1..z.2, F t) := by
  apply IsBigO.of_bound (∫ t in uIoc a 0, ‖F t‖)
  filter_upwards [fst,snd.eventually (Ioo_mem_nhdsLT ha)] with z x y
  rw [norm_one,mul_one]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply setIntegral_mono_set (intervalIntegrable_iff.mp hi.norm)
    (.of_forall fun t => norm_nonneg _) (Eventually.of_forall ?_)
  intro t ht
  rw [uIoc_of_le ha.le]
  exact ⟨(le_min x.1 y.1.le).trans_lt ht.1,ht.2.trans (max_le x.2.le y.2.le)⟩

lemma rem_bound (ha : a < 0) (l : ℝ) (hv : v ≠ 0) (N : ℂ) {F : Wave} (h : Reg F)
    (q : quad (fun t => F t - N)) : Bd a (rem l v N F) :=
  moving ha (SoftRetarded.density_int (free v) hv
    ((oscGood l).1.mul (h.sub continuousOn_const)) ((oscGood l).2.times q) ha)

variable (p : Model) (i j : Vec) (q b : Bool)
theorem contact_bound (ha : a < 0) (hv : v ≠ 0) : Bd a (contactRem p j q b v) := by
  let U := Trace.leg (mag j) b
  unfold contactRem
  apply rem_bound ha _ hv _ ((Dyson.leg (mag j) b).cf.mul (Dyson.leg (mag j) b).cf)
  rw [sq]
  exact (U.prod U).jet

theorem grad_bound (ha : a < 0) (hv : v ≠ 0) : Bd a (gradRem p i j q b v) := by
  unfold gradRem
  apply rem_bound ha _ hv _ (ccross _ _ _)
  let U := Dyson.leg (mag j) b
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simp
  have k : quad (vel U.v) := by simpa only [Trace.speed,U,sub_zero] using (Trace.speed (mag j) b).jet
  have f : bounded U.f := (Trace.leg (mag j) b).bd
  have g : bounded (vel U.v) := (Trace.speed (mag j) b).bd
  apply ((k.times g).add ((h.times (bmul f f)).const_mul_left (scalar i j))).neg_left.congr_left
  intro t
  simp only [Bulk.cross,InIn.contraction,vel,U]
  ring
end MWZ.Span
