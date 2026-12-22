module
public import MWZ.MeanCompact
/-! Control on an entire compact window, not just at fixed t/d. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q b : Bool) {n : ℕ} {G : Weight n} {a t h : ℝ}

lemma towards (ht : t < 0) : Tendsto (fun h => h*t) (𝓝[>] 0) future := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const t
  · filter_upwards [self_mem_nhdsWithin] with h hh using mul_neg_of_pos_of_neg hh ht

lemma pair (ht : t < 0) :
    Tendsto (fun h => (h*t,h*w.b)) (𝓝[>] 0) Trace.two :=
  (towards ht).prodMk (towards w.hb)

lemma uniform {P : ℝ × ℝ → Prop} (hp : ∀ᶠ z in Trace.two, P z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc w.a w.b, P (h*t,h*w.b) := by
  obtain ⟨s,hs,u,hu,r⟩ := mem_prod_iff.mp hp
  obtain ⟨z,hz,j⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  filter_upwards [self_mem_nhdsWithin,(towards w.ha).eventually (Ioo_mem_nhdsLT hz),
    (towards w.hb).eventually hu] with h hh e b
  intro t ht
  exact r (show (h*t,h*w.b) ∈ s ×ˢ u from ⟨j ⟨e.1.trans_le (mul_le_mul_of_nonneg_left
    ht.1 (mem_Ioi.mp hh).le),mul_neg_of_pos_of_neg hh (ht.2.trans_lt w.hb)⟩,b⟩)

lemma expand (z : ℂ) (hh : 0 < h) (ht : t < 0) :
    Bulk.power z (h*t) = (h:ℂ)^z * Bulk.power z t := by
  simp only [Bulk.power,← mul_neg,ofReal_mul]
  exact mul_cpow_ofReal_nonneg hh.le (neg_pos.mpr ht).le _

def normalized (ha : a < 0) (h : ℝ) : Bool → Wave := fun b t =>
  Trace.smallPart p hi hj q b ha (h*t,h*w.b) / (h:ℂ)^(3/2:ℂ)

lemma factor (ha : a < 0) (hh : 0 < h) (ht : t < 0) :
    normalized w p hi hj q ha h b t =
      Trace.smallPart p hi hj q b ha (h*t,h*w.b) / Trace.envelope (h*t) *
        Trace.envelope t := by
  have hn : (↑(-t:ℝ):ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'))
  rw [normalized,Trace.envelope,Trace.envelope,expand _ hh ht,Bulk.power]
  field_simp

lemma point (ha : a < 0) (e : mag i = mag j) (ht : t < 0) :
    Tendsto (fun h => normalized w p hi hj q ha h b t) (𝓝[>] 0) (𝓝 0) := by
  have u := ((Trace.smaller p hi hj q b e ha).comp (pair w ht)).mul_const (Trace.envelope t)
  rw [zero_mul] at u
  exact u.congr' (eventually_mem_nhdsWithin.mono fun _ hh => (factor w p hi hj q b ha hh ht).symm)

lemma majorize (ha : a < 0) (e : mag i = mag j) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc w.a w.b,
      ‖normalized w p hi hj q ha h b t‖ ≤ ‖Trace.envelope t‖ := by
  have u := (Trace.smaller p hi hj q b e ha).norm
  rw [norm_zero] at u
  filter_upwards [self_mem_nhdsWithin,uniform w (u.eventually (gt_mem_nhds one_pos))] with h hh v
  intro t ht
  rw [factor w p hi hj q b ha hh (ht.2.trans_lt w.hb),norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (le_of_lt (v t ht))

lemma continuous (ha : a < 0) (e : mag i = mag j) (hh : 0<h) (hw : a ≤ h*w.a) :
    ContinuousOn (normalized w p hi hj q ha h b) (Icc w.a w.b) := by
  let c := restrictTo a (h*w.b) ha (mul_neg_of_pos_of_neg hh w.hb)
  have r := residual_cont c p hi hj q b e
  have u : ContinuousOn (Trace.directPhase p q (mag j)) (Icc c.a c.b) := by
    unfold Trace.directPhase
    exact (power c _).const_mul _
  have v := (r.sub u).comp (f := fun t => h*t) (by fun_prop)
    (show MapsTo (fun t => h*t) (Icc w.a w.b) (Icc c.a c.b) from
      fun _ ht => ⟨hw.trans (mul_le_mul_of_nonneg_left ht.1 hh.le),mul_le_mul_of_nonneg_left ht.2 hh.le⟩)
  apply (v.div_const ((h:ℂ)^(3/2:ℂ))).congr
  intro t _
  simp only [normalized,Function.comp_apply,Pi.sub_apply,Trace.residual,c,restrictTo,add_sub_cancel_left]
end MWZ.Mean
