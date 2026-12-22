module
public import MWZ.PulseSplit
/-! The remainder has an ordinary zero limit before taking the average. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000

lemma safe_tone {z : ℂ} (hz : 0 < z.re) (ω : ℝ) :
    Mean.Safe (fun x => tone z ω (-x)) := by
  apply Mean.stable
  · exact (tone_cont z ω).comp (by fun_prop : ContinuousOn (fun x : ℝ => -x) (Iio 0))
      (fun _ ht => neg_pos.mpr ht)
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with x hx
  rw [size z ω (neg_pos.mpr hx.2),norm_one,mul_one]
  exact Real.rpow_le_one (neg_nonneg.mpr hx.2.le) (by linarith [hx.1]) hz.le

lemma safe_tail (l m k s : ℝ) : Mean.Safe (fun x => tailWave l k m s (-x)) := by
  apply Mean.Safe.scale
  apply Mean.Safe.add
  · exact (safe_tone (z := Δ (m+l)) (by norm_num [Δ,ix]) _).scale _
  exact (safe_tone (z := Δ (m+l)-1) (by norm_num [Δ,ix]) _).scale _

lemma tail_read (m l : ℝ) (hk : 0<k) (hs : s^2=1) :
    Reads (fun w => tailWave l k m s (-w.a)) 0 := by
  have h : k*(s+s)≠0 := by
    apply mul_ne_zero hk.ne'
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> norm_num
  have a := (fast (z := Δ (m+l)) (by norm_num [Δ,ix]) h).scale (direct k s s)
  have b := (fast (z := Δ (m+l)-1) (by norm_num [Δ,ix]) h).scale (nextCoeff l k s s)
  have z := (a.add b).scale (-(s:ℂ)*extNorm k)
  simp only [mul_zero,add_zero] at z
  exact z

lemma safe_pair (l : ℝ) (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (hm : m≠0) :
    Mean.Safe (fun x => pulse m k s u (-x) * pairEdge l k v dv x) := by
  apply Mean.stable
  · exact ((pulse_cont k s hu).comp (by fun_prop : ContinuousOn (fun x : ℝ => -x) (Iio 0))
      (fun _ ht => neg_pos.mpr ht)).mul (pair_cont l hv)
  have b : bounded (fun x => pulse m k s u (-x)) := by
    obtain ⟨K,hK,B⟩ := Fields.pulse_bound hu bu hm
    apply IsBigO.of_bound (K*2)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with t ht
    apply (B _ (neg_pos.mpr ht.2)).trans
    rw [norm_one,mul_one,Initial.growth]
    have p := pow_le_one₀ (neg_nonneg.mpr ht.2.le) (show -t≤1 by linarith [ht.1]) (n:=3)
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  simpa only [one_mul] using b.mul ((end_edge l hv hm).isBigO_one ℝ)

theorem read_subtracted (l : ℝ) (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (bv : BDData k (-s) v dv)
    (hk : 0 < k) (hs : s^2=1) (hm : m≠0)
    (wr : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = s*(x:ℂ)^2) :
    Reads (fun w => pulse m k s u (-w.a) * pairEdge l k v dv w.a - pole l k m (-w.a)) 0 := by
  obtain ⟨a,b⟩ := products hu bu hv bv hk hs wr
  have e := (small (decay (d := -1) l a b) (m+l) (k*(s+ -1))).sub
    (small (decay (d := 1) l a b) (m+l) (k*(s+1)))
  have f := (e.const_mul (extNorm k)).comp tendsto_neg_atBot_atTop
  rw [sub_zero,mul_zero] at f
  have q := safe_tone (z := Δ (m+l)-1) (by norm_num [Δ,ix]) 0
  have p : Mean.Safe (fun x => pole l k m (-x)) := q.scale _
  have d := ((safe_pair l hu bu hv hm).sub p).sub (safe_tail l m k s)
  have g := (d.read (x:=0) (by
    apply f.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    simpa only [neg_neg,Function.comp_apply] using (expansion (m:=m) (u:=u) (v:=v) (dv:=dv)
      l hk hs (neg_pos.mpr hx)).symm)).add (tail_read m l hk hs)
  simpa only [Pi.add_def,sub_add_cancel,add_zero] using g

end MWZ.Pulse
