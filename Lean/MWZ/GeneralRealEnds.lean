module
public import MWZ.GeneralRealBounds
public import MWZ.ExchangeDiffEnds

/-! Complete the past and late limits before making the central momentum
small. The physical comparison uses the same external vectors throughout.
Both limits of the difference refer to the actual 98-term channel. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralReal
open MWZ.Window MWZ.Window.Late MWZ.Spectrum
open MWZ.ExchangeDiff (surface closing)

def past (w : Cutoffs) (p : Model) (K : Mom) (u e : ℝ) :=
  limUnder atBot (fun x => Sample.error p K u e 0 (Sector.clip w x))

def value (p : Model) (K : Mom) (u e : ℝ) :=
  limUnder pos0 (fun x => past (surface x) p K u e)

structure Report (p : Model) (K : Mom) (u e C : ℝ) : Prop where
  past : ∀ w, Tendsto (fun x => Sample.error p K u e 0 (Sector.clip w x)) atBot
    (𝓝 (GeneralReal.past w p K u e))
  bound : ∀ w, ‖GeneralReal.past w p K u e‖ ≤ C*Tilt.rate u e
  late : ∀ w v : Cutoffs, -1≤w.b → w.b≤v.b →
    ‖GeneralReal.past w p K u e - GeneralReal.past v p K u e‖ ≤
    C*Tilt.rate u e * (-w.b)^((1:ℝ)/8)
  ends : Tendsto (fun x => GeneralReal.past (surface x) p K u e) pos0 (𝓝 (value p K u e))
  complete : ‖value p K u e‖ ≤ C*Tilt.rate u e
  simultaneous : Tendsto (Tilt.sampled (Sample.error p K u e 0)) Tilt.ends (𝓝 (value p K u e))

variable {p : Model} {K : Mom} {u e C : ℝ}
lemma report (j : Bounds (C*Tilt.rate u e) (Sample.error p K u e 0)) :
    Report p K u e C := by
  have r (w : Cutoffs) :
      Tendsto (fun x => Sample.error p K u e 0 (Sector.clip w x)) atBot
        (𝓝 (ExchangeReal.early (Sample.error p K u e 0) (-w.b))) := by
    apply (j.strip.past _ (neg_pos.mpr w.hb)).congr'
    filter_upwards [eventually_le_atBot w.b] with x hx
    have n : x < 0 := hx.trans_lt w.hb
    rw [neg_neg,Tilt.sampled,
      dite_eq_left (show (x,w.b).1 < 0 ∧ (x,w.b).2 < 0 from ⟨n,w.hb⟩)]
    simp only [Sector.clip,min_eq_left hx]
  have a (w) := (r w).limUnder_eq
  have h (w) : Tendsto (fun x => Sample.error p K u e 0 (Sector.clip w x)) atBot
        (𝓝 (past w p K u e)) := by rw [past,a]; exact r w
  obtain ⟨L,t,b⟩ := j.full.joint
  have m : Tendsto (fun x => past (surface x) p K u e) pos0 (𝓝 L) := by
    have n : Tendsto (fun x : ℝ => -x) pos0 future := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using ((tendsto_id (x := pos0)).mono_right (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).neg
      filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨_,i,_,l,g⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp t (ε/2) (half_pos he))
    filter_upwards [self_mem_nhdsWithin,n.eventually l] with x hx h'
    rw [past,a,closing (mem_Ioi.mp hx),neg_neg]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply le_of_tendsto ((j.strip.past x hx).dist tendsto_const_nhds)
    filter_upwards [i] with y hy
    exact (g hy h').le
  refine ⟨h,fun w => le_of_tendsto (h w).norm (.of_forall fun x => j.full.finite _),?_,?_,?_,?_⟩
  · intro w v hw hv
    rw [past,past,a,a]
    exact j.strip.limit _ _ (neg_pos.mpr v.hb) (neg_le_neg hv) (by linarith)
  · rw [value,m.limUnder_eq]; exact m
  · rw [value,m.limUnder_eq]; exact b
  · rw [value,m.limUnder_eq]; exact t

theorem estimate (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Mom, HardBand d D K → ∀ u : ℝ, 0<u →
      ∀ e : ℝ, 0<e → e≤1 → Report p K u e C := by
  obtain ⟨C,h,b⟩ := uniform p hd hD
  refine ⟨C,h,fun K band u hu e he he' => report ?_⟩
  have r : Sample.error p K u e 0 = Tilt.error p K u e := by
    funext w
    rw [Sample.error,Sample.same,Sample.same,Tilt.error]
  rw [r]
  exact b e he he' u hu K band

end MWZ.GeneralReal
