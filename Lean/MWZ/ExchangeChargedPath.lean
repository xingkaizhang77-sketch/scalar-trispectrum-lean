module
public import MWZ.ExchangeChargedRhs
public import MWZ.ExchangeCarrierPhysical

/-! Remove both real switches at fixed soft momentum for either attachment
of (c) and the single attachment of (b). The limiting h = r is used only
for the reference coefficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t r : ℝ → ℝ} {i : ℝ → Vec}
  {R T : ℝ} {J : Vec}

theorem path (hp : Physical p P) (ha : p.α≠0) (c a : Bool)
    (dr : Tendsto r pos0 (𝓝 R)) (dh : Tendsto h pos0 (𝓝 R))
    (dt : Tendsto t pos0 (𝓝 T)) (di : Tendsto i pos0 (𝓝 J))
    (hr : 0<R) (ht : 0<T) (hi : 0<mag J) (hs : R<T+mag J) :
    (∀ᶠ q in pos0, inner p c a (h q) (t q) (i q)) ∧
    Result p P a (fun q => weight p c a (r q) (h q) (t q) (i q)) (weight p c a R R T J) := by
  let d := min R (min T (mag J)) / 2
  let D := max R (max T (mag J)) + 1
  have hd : 0<d := half_pos (lt_min hr (lt_min ht hi))
  have l : d<R := by unfold d;linarith [min_le_left R (min T (mag J))]
  have m : d<T := by unfold d;linarith [(min_le_right R (min T (mag J))).trans (min_le_left _ _)]
  have n : d<mag J := by unfold d;linarith [(min_le_right R (min T (mag J))).trans (min_le_right _ _)]
  have l' : R<D := (le_max_left _ _).trans_lt (lt_add_one _)
  have m' : T<D := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have n' : mag J<D := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have dj : Tendsto (fun q => mag (i q)) pos0 (𝓝 (mag J)) :=
    ExchangeBox.vector_cont.continuousAt.tendsto.comp di
  let s := {q : ℝ | h q∈Icc d D ∧ t q∈Icc d D ∧ mag (i q)∈Icc d D ∧ h q<t q+mag (i q)}
  have w : s∈pos0 := (dh.eventually (Icc_mem_nhds l l')).and
    ((dt.eventually (Icc_mem_nhds m m')).and ((dj.eventually (Icc_mem_nhds n n')).and
      (dh.eventually_lt (dt.add dj) hs)))
  have kh : Range (safe s h R) d D := by
    refine ⟨fun q => ?_,safe_limit w dh⟩
    simp only [safe]
    split
    · rename_i H;exact H.1.1
    exact ⟨l.le,l'.le⟩
  have kt : Range (safe s t T) d D := by
    refine ⟨fun q => ?_,safe_limit w dt⟩
    simp only [safe]
    split
    · rename_i H;exact H.1.2.1
    exact ⟨m.le,m'.le⟩
  have ki : Range (fun q => mag (safe s i J q)) d D := by
    refine ⟨fun q => ?_,ExchangeBox.vector_cont.continuousAt.tendsto.comp (safe_limit w di)⟩
    simp only [safe]
    split
    · rename_i H;exact H.1.2.2.1
    exact ⟨n.le,n'.le⟩
  have gap (q) : safe s h R q < safe s t T q + mag (safe s i J q) := by
    simp only [safe]
    split
    · rename_i H;exact H.1.2.2.2
    exact hs
  have x := safe_limit w dr
  have y : 0 < safe s r R 0 := by rwa [safe_zero]
  have N : Tendsto (fun q => amplitude p c a (safe s r R q)) pos0
      (𝓝 (amplitude p c a (safe s r R 0))) :=
    (((x.ofReal.pow 2).neg).mul (end_norm x y)).const_mul _
  have E := resolved x y (kh.scales hd)
    (routing hp ha a c x (by rw [safe_zero,safe_zero]) hd kh kt ki gap)
    (local_source hp a c hd kh kt ki) N hp ha
  have A : ∀ q, inner p c a (safe s h R q) (safe s t T q) (safe s i J q) := E.1
  have B : Result p P a (fun q => weight p c a (safe s r R q) (safe s h R q)
      (safe s t T q) (safe s i J q))
      (weight p c a (safe s r R 0) (safe s h R 0) (safe s t T 0) (safe s i J 0)) := E.2
  simp only [safe_zero] at B
  refine ⟨?_,B.congr ?_⟩
  · filter_upwards [w,self_mem_nhdsWithin] with q u z
    simpa only [safe,ite_eq_left (show q∈s ∧ q≠0 from ⟨u,(mem_Ioi.mp z).ne'⟩)] using A q
  filter_upwards [w,self_mem_nhdsWithin] with q u z
  simp only [safe,ite_eq_left (show q∈s ∧ q≠0 from ⟨u,(mem_Ioi.mp z).ne'⟩)]

end MWZ.ExchangeCharged
