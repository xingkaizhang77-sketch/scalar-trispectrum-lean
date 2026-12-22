module
public import MWZ.ExchangeArmFP
/-! Iterated physical boundary values. At each sufficiently small positive q,
first take the Abel parameter e to zero. Then send q to zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Window MWZ.External MWZ.Spectrum

def Reads (F : ℝ → ℝ → ℂ) (v : ℂ) : Prop :=
  ∃ L : Wave, (∀ᶠ q in pos0, Tendsto (F q) pos0 (𝓝 (L q))) ∧ Tendsto L pos0 (𝓝 v)
variable {F G : ℝ → ℝ → ℂ} {v w : ℂ}

lemma Reads.congr (h : Reads F v)
    (g : ∀ᶠ q in pos0, ∀ᶠ e in pos0, F q e = G q e) : Reads G v := by
  obtain ⟨L,t,u⟩ := h
  exact ⟨L,(t.and g).mono fun _ h => h.1.congr' h.2,u⟩

lemma Reads.add (h : Reads F v) (g : Reads G w) :
    Reads (fun q e => F q e + G q e) (v+w) := by
  obtain ⟨L,t,u⟩ := h
  obtain ⟨M,r,s⟩ := g
  exact ⟨fun q => L q+M q,(t.and r).mono fun _ h => h.1.add h.2,u.add s⟩

lemma Reads.sub (h : Reads F v) (g : Reads G w) :
    Reads (fun q e => F q e - G q e) (v-w) := by
  obtain ⟨L,t,u⟩ := h
  obtain ⟨M,r,s⟩ := g
  exact ⟨fun q => L q-M q,(t.and r).mono fun _ h => h.1.sub h.2,u.sub s⟩

lemma Reads.mul (h : Reads F v) (g : Reads G w) :
    Reads (fun q e => F q e * G q e) (v*w) := by
  obtain ⟨L,t,u⟩ := h
  obtain ⟨M,r,s⟩ := g
  exact ⟨fun q => L q*M q,(t.and r).mono fun _ h => h.1.mul h.2,u.mul s⟩

lemma Reads.div (h : Reads F v) (g : Reads G w) (hw : w ≠ 0) :
    Reads (fun q e => F q e / G q e) (v/w) := by
  obtain ⟨L,t,u⟩ := h
  obtain ⟨M,r,s⟩ := g
  exact ⟨fun q => L q/M q,(t.and (r.and (s.eventually (eventually_ne_nhds hw)))).mono
    fun _ h => h.1.div h.2.1 h.2.2,u.div s hw⟩

lemma Reads.pow (h : Reads F v) (n : ℕ) :
    Reads (fun q e => F q e ^ n) (v^n) := by
  obtain ⟨L,t,u⟩ := h
  exact ⟨fun q => L q^n,t.mono fun _ h => h.pow n,u.pow n⟩

lemma Reads.exp (h : Reads F v) :
    Reads (fun q e => Complex.exp (F q e)) (Complex.exp v) := by
  obtain ⟨L,t,u⟩ := h
  exact ⟨fun q => Complex.exp (L q),t.mono fun _ h => h.cexp,u.cexp⟩

lemma frozen {U : Wave} (h : Tendsto U pos0 (𝓝 v)) : Reads (fun q _ => U q) v :=
  ⟨U,.of_forall fun _ => tendsto_const_nhds,h⟩

lemma const (v : ℂ) : Reads (fun _ _ => v) v := frozen tendsto_const_nhds

lemma soften : Reads (fun q _ => (q:ℂ)) 0 := by
  apply frozen
  simpa only [ofReal_zero] using ((continuous_ofReal.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ))))

lemma damp : Reads (fun _ e => (e:ℂ)) 0 := by
  refine ⟨fun _ => 0,.of_forall fun _ => ?_,tendsto_const_nhds⟩
  simpa only [ofReal_zero] using ((continuous_ofReal.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ))))

variable {K : Wave}
def freq (K : Wave) (q e : ℝ) := (e:ℂ) + K q

lemma frequency (h : Tendsto K pos0 (𝓝 v)) : Reads (freq K) v := by
  unfold freq
  simpa only [zero_add] using damp.add (frozen h)

lemma freq_pos (h : ∀ q, (K q).re = 0) (q : ℝ) {e : ℝ} (he : 0<e) :
    0<(freq K q e).re := by simpa [freq,h] using he

end MWZ.ExchangeAbel
