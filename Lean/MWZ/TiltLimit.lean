module
public import MWZ.TiltRelease
/-! Remove boundaries together, or vary them arbitrarily during the soft
limit. The sufficient relation between the soft scale and the regulator
is explicit and is not a claim of uniform convergence for arbitrary paths. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late MWZ.Spectrum
variable (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D)
    (K : ℝ → Mom) (E : ℝ → ℝ)

def band (d D : ℝ) (K : ℝ → Mom) :=
  ∀ᶠ s in pos0, HardBand d D (K s) ∧ K s 0+K s 1+(K s 2+K s 3)=0 ∧ mag (K s 0+K s 1)=s

def released (s e : ℝ) := limUnder ends (sampled (error p (K s) s e))

lemma valid (s : ℝ) (hs : 0<s) (e : ℝ) (he : 0<e) (he' : e ≤ 1)
    (b : HardBand d D (K s)) (m : K s 0+K s 1+(K s 2+K s 3)=0)
    (u : mag (K s 0+K s 1)=s) (hd : 0<d) (hD : 0<D) :
    Tendsto (sampled (error p (K s) s e)) ends (𝓝 (released p K s e)) := by
  obtain ⟨_,_,v⟩ := Tilt.uniform p hd hD
  obtain ⟨_,t,_⟩ := (v e he he' s hs _ b m u).joint
  unfold released
  rw [t.limUnder_eq]
  exact t

include hd hD in
theorem simultaneous (b : band d D K) (pos : ∀ᶠ s in pos0, 0<E s ∧ E s ≤ 1)
    (r : Tendsto (fun s => rate s (E s)) pos0 (𝓝 0)) :
    (∀ w : ℝ → Cutoffs, Tendsto (fun s => error p (K s) s (E s) (w s)) pos0 (𝓝 0)) ∧
    Tendsto (fun s => released p K s (E s)) pos0 (𝓝 0) := by
  obtain ⟨C,_,v⟩ := Tilt.uniform p hd hD
  have t := r.const_mul C
  rw [mul_zero] at t
  constructor
  · intro w
    apply squeeze_zero_norm' _ t
    filter_upwards [b,pos,self_mem_nhdsWithin] with s l e h
    exact (v _ e.1 e.2 _ h _ l.1 l.2.1 l.2.2).finite _
  · apply squeeze_zero_norm' _ t
    filter_upwards [b,pos,self_mem_nhdsWithin] with s l e h
    obtain ⟨_,g,u⟩ := (v _ e.1 e.2 _ h _ l.1 l.2.1 l.2.2).joint
    rwa [released,g.limUnder_eq]

include hd hD in
theorem iterated (b : band d D K) :
    Tendsto (fun e => limUnder pos0 (fun s => released p K s e)) pos0 (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he
  have t : Tendsto (fun s => rate s e) pos0 (𝓝 0) := by
    simpa only [rate,id_eq,pos0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))).pow 2).div_const (e^23)
  exact (simultaneous p hd hD K (fun _ => e) b (.of_forall fun _ => ⟨he.1,he.2.le⟩) t).2.limUnder_eq.symm

lemma diagonal_rate :
    Tendsto (fun s : ℝ => s ^ ((1:ℝ)/24)) pos0 pos0 ∧
    Tendsto (fun s : ℝ => rate s (s ^ ((1:ℝ)/24))) pos0 (𝓝 0) := by
  have u (z : ℝ) (hz : 0<z) : Tendsto (fun s : ℝ => s ^ z) pos0 (𝓝 0) := by
    simpa [Real.zero_rpow hz.ne'] using
      (show Continuous (fun s : ℝ => s ^ z) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨u _ (by norm_num),?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using Real.rpow_pos_of_pos (mem_Ioi.mp hs) _
  · apply (u (25/24) (by norm_num)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have j := mem_Ioi.mp hs
    rw [rate,← Real.rpow_mul_natCast j.le,← Real.rpow_natCast s 2,← Real.rpow_sub j]
    norm_num
end MWZ.Tilt
