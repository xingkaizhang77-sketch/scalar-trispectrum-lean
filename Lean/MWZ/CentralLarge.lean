module
public import MWZ.CentralSignals
/-! Derive the leading waveforms from the same finite-parameter readouts.
The hard scales are held fixed. No division by a signal is made. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window
variable (D : Data) (p : Model)

def scale (n : ℝ) : Model :=
  if h : 0 < n then
    ⟨p.α,p.Λ,p.c,n*p.l,(n*p.m)^2+9/4-(1-p.c)*(n*p.l)^2,p.scale_pos,by
      have t : 0 < (n*p.m)^2 := sq_pos_of_pos (mul_pos h (Action.mu_pos p.principal))
      linarith⟩
  else p

lemma mass {n : ℝ} (hn : 0 < n) : (scale p n).m = n*p.m := by
  have h := mul_pos hn (Action.mu_pos p.principal)
  change Action.mu _ _ _ = _
  simp only [scale,dite_eq_left hn,Action.mu,sub_add_cancel,add_sub_cancel_right]
  exact Real.sqrt_sq h.le

def leadingA (n : ℝ) := TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m)
  (D.k+D.k) (D.t+D.t) (D.k*D.k*D.t*D.t)
def leadingB (n : ℝ) :=
  let T := D.x+D.y+D.z
  TeX.singleWave p.α p.Λ p.c (n*p.l) (n*p.m) D.x D.y D.z D.r (D.x/T) (D.y/T) (D.z/T)
def leadingC (n : ℝ) := TeX.squeezedWave p.α p.Λ p.c (n*p.l) (n*p.m) D.k D.k D.s

def Leading (K : Mom) (j : ℕ) : Prop :=
  Tendsto (fun n : ℝ => n*((A D (scale p n) j).re - leadingA D p n)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℝ => n*((B D (scale p n) K).re - leadingB D p n)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℝ => n^2*((C D (scale p n) D.s).re - leadingC D p n)) atTop (𝓝 0)

theorem asymptotic (ha : p.α ≠ 0) (hl : p.m < p.l) (K : Mom) (j : ℕ)
    (input : ∀ n, 0 < n → Placed D (scale p n) K j) : Leading D p K j := by
  have hm := Action.mu_pos p.principal
  have a := AppendixA.leading p.α p.Λ p.c p.l p.m D.k D.k D.t D.t D.s
    p.scale_pos hm hl D.hk D.hk D.ht D.ht D.hs
  obtain ⟨b,eb,tb⟩ := AppendixB.leading (c := p.c) ha p.scale_pos hl hm
    D.hx D.hy D.hz D.hr D.ax D.ay D.az
  obtain ⟨c,ec,tc⟩ := AppendixC.leading (c := p.c) ha p.scale_pos hl hm D.hk D.hk D.hs
  refine ⟨a.congr' ?_,tb.congr' ?_,tc.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(input n hn).1,ofReal_re,EqA,mass p hn,FiniteMatch.collapsed_eq]
    simp only [scale,dite_eq_left hn,leadingA]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := ofReal_injective (Moving.unique_value (eb n hn)
      (FiniteMatch.single ha p.scale_pos (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
        D.hx D.hy D.hz D.hr D.ax D.ay D.az))
    rw [(input n hn).2.1,ofReal_re,EqB,mass p hn,h,pow_one]
    simp only [scale,dite_eq_left hn,leadingB]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := ofReal_injective (Moving.unique_value (ec n hn)
      (FiniteMatch.squeezed ha p.scale_pos (mul_pos hn (hm.trans hl)) (mul_pos hn hm)
        D.hk D.hk D.hs))
    rw [(input n hn).2.2 D.s D.hs,ofReal_re,EqC,mass p hn,h]
    simp only [scale,dite_eq_left hn,leadingC]

theorem main (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (scale p n) g pot) ∧
    (p.m < p.l → ∀ K, route D K → ∀ j, Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Verified D (scale p n) g pot := by
    apply verify D _ g pot hg
    · simpa only [scale,dite_eq_left hn] using ha
    · simpa only [scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨verify D p g pot hg ha hl,t,fun h K k j =>
    asymptotic D p ha h K j (fun n hn => (t n hn).finite K k j)⟩

end MWZ.Central
