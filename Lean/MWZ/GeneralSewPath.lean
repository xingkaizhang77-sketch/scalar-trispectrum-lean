module
public import MWZ.LocalPaper
public import MWZ.EndBoth

/-! Vary all four hard magnitudes before taking the collapsed limit.
Separate the soft phase, which need not converge, from its continuous
coefficient before comparing the printed expressions. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralSew
open MWZ.Window MWZ.Moving MWZ.Spectrum Clock.AppendixA

variable {K L : ℝ} {k₁ k₂ k₃ k₄ : ℝ → ℝ}

lemma prefactor_limit (p : Model) (hK : 0 < K) (hL : 0 < L)
    (h₁ : Tendsto k₁ pos0 (𝓝 K)) (h₂ : Tendsto k₂ pos0 (𝓝 K))
    (h₃ : Tendsto k₃ pos0 (𝓝 L)) (h₄ : Tendsto k₄ pos0 (𝓝 L)) :
    Tendsto (fun s => prefactor p.α p.Λ p.m (k₁ s) (k₂ s) (k₃ s) (k₄ s))
      pos0 (𝓝 (prefactor p.α p.Λ p.m K K L L)) := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have hp : 0 < p.Λ := p.scale_pos
  have ht : 0 < 1 - Real.exp (-2*Real.pi*p.m) := by
    apply sub_pos.mpr
    rw [Real.exp_lt_one_iff,neg_mul,neg_mul]
    exact neg_lt_zero.mpr (by positivity)
  have a := ((h₁.add h₂).mul (h₃.add h₄)).rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))
  have b := (((h₁.mul h₂).mul h₃).mul h₄).pow 3
  unfold prefactor
  exact (a.const_mul _).div ((b.const_mul _).mul_const _) (by positivity)

def modulation (p : Model) (N R D : ℝ) : ℂ :=
  ↑(4 * N * Real.cos (p.l * Real.log R)) *
    (((AppendixA.opposite p.l p.m : ℂ) + I * (AppendixA.same p.m : ℂ)) *
      AppendixA.vertex p.c p.l p.m * conj (AppendixA.vertex p.c p.l (-p.m)) * Clock.cross p.l p.m /
      (D : ℂ) ^ ix p.m)

lemma modulation_eq (p : Model) (N R D s : ℝ) (hd : 0 < D) :
    nonlocalSignal N p.c p.l p.m R (s^2 / D) =
    (modulation p N R D * ((s^2 : ℝ) : ℂ) ^ ix p.m).re := by
  have real_mul (x : ℝ) (z : ℂ) : ((x:ℂ) * z).re = x * z.re := by simp
  rw [modulation,nonlocalSignal,ofReal_div,div_cpow_ofReal_nonneg (sq_nonneg s) hd.le,
    mul_assoc (↑(4 * N * Real.cos (p.l * Real.log R)) : ℂ),real_mul,
    div_mul_eq_mul_div,mul_div_assoc]
  ring

lemma local_limit (p : Model) {N R : ℝ} {n r : ℝ → ℝ} (hr : 0 < R)
    (hN : Tendsto n pos0 (𝓝 N)) (hR : Tendsto r pos0 (𝓝 R)) :
    Tendsto (fun s => localSignal (n s) p.c p.l p.m (r s)) pos0
      (𝓝 (localSignal N p.c p.l p.m R)) := by
  have h : ContinuousAt (fun x : ℝ × ℝ => localSignal x.1 p.c p.l p.m x.2) (N,R) := by
    unfold localSignal
    fun_prop (disch := exact hr.ne')
  exact h.tendsto.comp (hN.prodMk_nhds hR)

lemma modulation_limit (p : Model) {N R D : ℝ} {n r d : ℝ → ℝ} (hr : 0 < R) (hd : 0 < D)
    (hN : Tendsto n pos0 (𝓝 N)) (hR : Tendsto r pos0 (𝓝 R)) (hD : Tendsto d pos0 (𝓝 D)) :
    Tendsto (fun s => modulation p (n s) (r s) (d s)) pos0 (𝓝 (modulation p N R D)) := by
  have cos := Real.continuous_cos.continuousAt.tendsto.comp ((hR.log hr.ne').const_mul p.l)
  have pow := hD.ofReal.cpow (tendsto_const_nhds (x := ix p.m)) (ofReal_mem_slitPlane.mpr hd)
  unfold modulation
  exact ((hN.const_mul 4).mul cos).ofReal.mul (tendsto_const_nhds.div pow
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hd.ne'))))

lemma phase_limit (p : Model) {w : ℝ → ℂ} {c : ℂ} (h : Tendsto w pos0 (𝓝 c)) :
    Tendsto (fun s => (w s * ((s^2 : ℝ) : ℂ) ^ ix p.m).re -
      (c * ((s^2 : ℝ) : ℂ) ^ ix p.m).re) pos0 (𝓝 0) := by
  have b := tendsto_iff_norm_sub_tendsto_zero.mp h
  apply squeeze_zero_norm' _ b
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : ‖((s^2 : ℝ) : ℂ) ^ ix p.m‖ = 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos (show 0 < s from hs))]
    simp [ix]
  rw [← sub_re,← sub_mul,Real.norm_eq_abs]
  exact (abs_re_le_norm _).trans (by rw [norm_mul,hp,mul_one])

theorem printed_limit (p : Model) (hj : 0 < K) (hl : 0 < L)
    (h₁ : Tendsto k₁ pos0 (𝓝 K)) (h₂ : Tendsto k₂ pos0 (𝓝 K))
    (h₃ : Tendsto k₃ pos0 (𝓝 L)) (h₄ : Tendsto k₄ pos0 (𝓝 L)) :
    Tendsto (fun s => (TeX.collapsedFinite p.α p.Λ p.c p.l p.m
        (k₁ s) (k₂ s) (k₃ s) (k₄ s) s : ℂ) -
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m K K L L s : ℂ)) pos0 (𝓝 0) := by
  have hN := prefactor_limit p hj hl h₁ h₂ h₃ h₄
  have hR := (h₃.add h₄).div (h₁.add h₂) (add_pos hj hj).ne'
  have hD := (h₁.add h₂).mul (h₃.add h₄)
  have hr := div_pos (add_pos hl hl) (add_pos hj hj)
  have hd := mul_pos (add_pos hj hj) (add_pos hl hl)
  have d := phase_limit p (modulation_limit p hr hd hN hR hD)
  have c := (local_limit p hr hN hR).sub_const (localSignal
    (prefactor p.α p.Λ p.m K K L L) p.c p.l p.m ((L+L)/(K+K)))
  rw [sub_self] at c
  have t := (c.add d).ofReal
  rw [add_zero,ofReal_zero] at t
  apply t.congr'
  filter_upwards [hD.eventually (lt_mem_nhds hd)] with s hs
  rw [← Paper.FiniteMatch.collapsed_eq,← Paper.FiniteMatch.collapsed_eq]
  simp only [AppendixA.signal,modulation_eq p _ _ _ s hs,modulation_eq p _ _ _ s hd,
    Pi.div_apply,ofReal_add,ofReal_sub]
  ring
end MWZ.GeneralSew
