module
public import MWZ.ExchangeCarrierApply

/-! On the final interval the hard current removes two powers of the
scale factor. The remaining half-power bound holds up to zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {a : Bool} {M H : Weight} {C : ℝ}

theorem finalTime {X : ℝ → Wave} (reg : ∀ q, Reg (X q))
    (c : ∀ q t, t ∈ late → ‖X q t‖ ≤ C)
    (h : ∀ t ∈ late, Tendsto (fun q => X q t) pos0 (𝓝 (X 0 t))) :
    FinalTime (fromCurrent X) := by
  have b (q e : ℝ) (he : 0≤e) (t : ℝ) (ht : t ∈ late) :
      ‖fromCurrent X q e t * Bulk.power (3/2) t‖ ≤ C * profile t := by
    have l := neg_pos.mpr ht.2
    have r := (mul_le_of_le_one_left (norm_nonneg (X q t)) (Span.contraction he l.le)).trans
      (c q t ht)
    rw [fromCurrent,norm_mul,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2,
        norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos l,show (3/2:ℂ).re = 3/2 by norm_num]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right r (sq_nonneg _))
      (Real.rpow_nonneg l.le _)).trans_eq
    rw [ExchangeLate.profile,show -(1/2:ℝ) = 3/2 - (2:ℕ) by norm_num,Real.rpow_sub l,Real.rpow_natCast]
    ring
  refine ⟨fun q _ => current_reg (reg q),fun q e he => ⟨_,b q e he⟩,?_,?_⟩
  · intro q
    exact ⟨⟨C,epsSign.mono fun _ he => b q _ he⟩,fun t _ =>
      ((dampMoves epsMoves t).mul_const _).div_const _,fun _ => current_reg (reg q)⟩
  exact ⟨⟨C,.of_forall fun q => b q 0 le_rfl⟩,fun t ht =>
    ((h t ht).const_mul _).div_const _,fun q => current_reg (reg q)⟩

lemma local_bound (hp : Physical p P) (a : Bool) {B : ℝ} (hB : 0<B) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, t<0 → -t≤B → ‖P a t‖ ≤ C := by
  obtain ⟨D,m⟩ := gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  let N := SoftRetarded.weight (-p.l) p.m I (extNorm 1)
  let L := ‖BD.g p.l p.m p.m‖ + ‖BD.g p.l p.m (-p.m)‖
  have l : 0≤L := by unfold L;positivity
  refine ⟨(max D 0 + ‖(p.c:ℂ)‖*L) * B^((3:ℝ)/2) + ‖N‖,by positivity,?_⟩
  intro t ht h
  have u := neg_pos.mpr ht
  have one (w : ℝ) : ‖Bulk.power (ix w) t‖ = 1 := by
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos u]
    simp [ix]
  have j : ‖SoftRetarded.oscillations 1 p.m (BD.g p.l p.m) t‖ ≤ L := by
    unfold SoftRetarded.oscillations
    rw [neg_one_mul]
    apply (norm_add_le _ _).trans_eq
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos u,norm_cpow_eq_rpow_re_of_pos u]
    simp [ix,L]
  have e : P a t = (gap p.l p.m p.c (P a) t +
      (p.c:ℂ) * SoftRetarded.oscillations 1 p.m (BD.g p.l p.m) t) * Bulk.power (3/2) t +
      Bulk.power (ix (-p.l)) t * N := by
    have o : Bulk.power (3/2) t ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr u.ne'))
    rw [gap,sub_add_cancel,div_mul_cancel₀ _ o,localTerm,sub_add_cancel]
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,one,one_mul]
  apply add_le_add_left
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add ((m _ ht).trans (le_max_left _ _)) (mul_le_mul_of_nonneg_left j (norm_nonneg _))
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos u,show (3/2:ℂ).re=3/2 by norm_num]
  exact Real.rpow_le_rpow u.le h (by norm_num)

lemma Result.congr {F : ℝ → Wave} (h : Result p P a M F)
    (u : ∀ᶠ q in pos0, M q = H q) : Result p P a H F := by
  refine ⟨(u.and h.integrable).mono fun _ j => j.1 ▸ j.2,h.ref,⟨?_,?_⟩,?_⟩
  · apply h.compared.error.congr
    filter_upwards [u] with q e
    rw [e]
    exact .of_forall fun _ => rfl
  · intro w
    apply (h.compared.coeff w).congr
    filter_upwards [u] with q e
    rw [e]
    exact .of_forall fun _ => rfl
  · intro v hv
    obtain ⟨A,b,d,t⟩ := h.terminal v hv
    have w : unexpanded p a M =ᶠ[pos0] unexpanded p a H :=
      u.mono fun _ eq => by unfold unexpanded;rw [eq]
    refine ⟨A,b,(w.and d).mono fun _ j => j.1 ▸ j.2,t.congr' ?_⟩
    have mv : Tendsto (fun q => Triad.dilation v*q) pos0 pos0 := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [mul_zero] using epsMoves.const_mul (Triad.dilation v)
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_pos (Real.exp_pos _) (mem_Ioi.mp hk)
    filter_upwards [w,mv.eventually w] with q x y
    simp only [Triad.sample,x,y]
end MWZ.ExchangeCarrier
