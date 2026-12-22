module
public import MWZ.MoveCarrier
import all Clock.ShiftEndpoint
import all Clock.CommonLate
/-! A moving derivative source. Use the Wronskian of the actual
phase-shifted light solution with either heavy mode. Both endpoints
are kept. Only the difference of the two SK brackets is small at zero. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open Clock.InIn
variable {r m s : ℝ} {u du : Wave} (l : ℝ)

def pairEdge (r : ℝ) (u du : Wave) (x : ℝ) :=
  earlyBracket l (external r (-1) (by norm_num)) u du x -
  earlyBracket l (external r 1 (by norm_num)) u du x

lemma edge_at_zero : pairEdge l r u du 0 = 0 := by simp [pairEdge,earlyBracket]

lemma end_edge (hu : Free r (Δ m) u du) (hm : m ≠ 0) :
    Tendsto (pairEdge l r u du) future (𝓝 0) := by
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  have f := light_jet r (-1) (extNorm r) (by norm_num)
  have g := light_jet r 1 (extNorm r) (by norm_num)
  have diff : quad (fun b => U.f b-V.f b) := by
    simpa [U,V,external] using f.value.sub g.value
  have d := quad.times ((diff.const_mul_left (ix l)).add (f.slope.sub g.slope)) (phase_bounded l)
  have a := diff.times (phase_bounded l)
  obtain ⟨b,c⟩ := free_control hu hm (-1)
  have v := (damped (controlled_cmp (m := m) (by norm_num) b) d).sub
    (damped (controlled_cmp (m := m) (by norm_num) c) a)
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  simp only [pairEdge,earlyBracket,Bulk.logDeriv,U,V,external]
  field_simp
  ring

lemma incoming_slope {u du : Wave} (b : Incoming r s u du) :
    pastBound (fun x : ℝ => du x/x) := by
  have w := (b.2.isBigO_one ℝ).add (b.1.const_mul_left (Bulk.freq r s))
  apply w.congr_left
  intro x
  ring

lemma start_edge {k d : ℝ} {U : Leg} (hu : Incoming r s u du)
    (hU : Incoming k d U.f U.v) : pastBound (earlyBracket l U u du) := by
  have a : pastBound (fun x : ℝ => (x:ℂ)⁻¹) := by
    simpa using ((tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal.isBigO_one ℝ)
  have b : pastBound (Bulk.power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_lt_atBot 0] with x hx
    rw [CommonLate.phase_one l x hx]
    simp
  have z := b.mul (((((hU.1.mul a).const_mul_left (ix l)).add
    (by simpa only [one_mul] using incoming_slope hU)).mul hu.1).sub
      (hU.1.mul (incoming_slope hu) |>.trans (by simp only [one_mul];exact isBigO_refl _ _)))
  simp only [one_mul] at z
  apply z.congr_left
  intro x
  unfold earlyBracket
  ring

def E (m l : ℝ) := (Δ m-ix l)*(3-Δ m-ix l)
def push (m l : ℝ) (U : Leg) : Wave :=
  E m l • (Bulk.power (ix l)*U.f) - (2*ix l) • (Bulk.power (ix l)*vel U.v)
def pushed (m l : ℝ) (U : Leg) : Sol U.k (Δ m) (push m l U) :=
  let W := (Cutoffs.mk (-1) (-1) (by norm_num) (by norm_num)).window l m
  { f := W.P*U.f
    v := rate W U
    first := fun x hx => (phase_source W U x hx).1
    second := fun x hx => (phase_source W U x hx).2
    cf := ((W.cp.mul U.cf).const_smul _).sub ((W.cp.mul (cvel U.cv)).const_smul _) }

lemma pair_cont (hu : Free r (Δ m) u du) : Bulk.Reg (pairEdge l r u du) := by
  have b (U : Leg) : Bulk.Reg (earlyBracket l U u du) := by
    let G := pushed m l U
    have c : Bulk.Reg G.v := fun x hx => (G.second x hx).continuousAt.continuousWithinAt
    have a : Bulk.Reg u := fun x hx => (hu.d x hx).continuousAt.continuousWithinAt
    have d : Bulk.Reg du := fun x hx => (hu.dd x hx).continuousAt.continuousWithinAt
    exact ((c.mul a).sub (G.cont.mul d)).div (continuous_ofReal.pow 2).continuousOn
      fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  exact (b _).sub (b _)

lemma edge_bounded (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ≤ 0, ‖pairEdge l r u du x‖ ≤ M := by
  have z := (start_edge (k := r) (d := -1) (U := external r (-1) (by norm_num)) l bd.incoming
    (by simpa [external] using light_incoming r (-1) (extNorm r) (by norm_num))).sub
      (start_edge (k := r) (d := 1) (U := external r 1 (by norm_num)) l bd.incoming
        (by simpa [external] using light_incoming r 1 (extNorm r) (by norm_num)))
  obtain ⟨K,hK⟩ := z.bound
  obtain ⟨a,ha⟩ := eventually_atBot.mp hK
  have t := (end_edge l hu hm).norm
  rw [norm_zero] at t
  obtain ⟨b,hb,B⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (t.eventually (gt_mem_nhds one_pos))
  obtain ⟨J,U⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((pair_cont l hu).mono (show Icc a b ⊆ Iio 0 from fun _ h => h.2.trans_lt hb))
  refine ⟨max 1 (max K J),le_trans zero_le_one (le_max_left _ _),?_⟩
  intro x hx
  rcases hx.eq_or_lt with h|h
  · rw [h,edge_at_zero,norm_zero];exact le_trans zero_le_one (le_max_left _ _)
  rcases le_or_gt x b with j|j
  · apply le_trans _ (le_max_right _ _)
    rcases le_or_gt x a with i|i
    · apply le_trans _ (le_max_left _ _)
      simpa [pairEdge] using ha x i
    exact (U x ⟨i.le,j⟩).trans (le_max_right _ _)
  exact le_trans (le_of_lt (B ⟨j,h⟩)) (le_max_left _ _)

end MWZ.Moving
