module
public import MWZ.ExchangeChargedRouting
/-! Integrable majorants at the hard end of the twice-mixed graph. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t : ℝ → ℝ} {i : ℝ → Vec} {d D : ℝ}

def multiplier (p : Model) (x y : ℝ) :=
  -(x:ℂ)^2 * extNorm x * scaleMix p y

lemma multiplier_bound (p : Model) (hd : 0<d) (D : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc d D, ∀ y ∈ Icc d D, ‖multiplier p x y‖ ≤ C := by
  let f : (ℝ × ℝ) → ℂ := fun v => multiplier p v.1 v.2
  have m : ContinuousOn f (Icc d D ×ˢ Icc d D) := by
    intro v hv
    have hx := hd.trans_le hv.1.1
    have hy := hd.trans_le hv.2.1
    have j := ((hasDerivAt_id' (v.2:ℂ)).cpow_const
      (c := -3+ix p.l) (ofReal_mem_slitPlane.mpr hy)).continuousAt
    have k : ContinuousAt (fun v : ℝ × ℝ => SoftRetarded.dilation v.2 p.l) v :=
      (j.comp (continuous_ofReal.continuousAt (x:=v.2))).comp (continuous_snd.continuousAt (x:=v))
    apply ContinuousAt.continuousWithinAt
    unfold f multiplier scaleMix extNorm
    fun_prop (disch := simp [hx.ne'])
  obtain ⟨C,j⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn m
  exact ⟨C,fun x hx y hy => j (x,y) ⟨hx,hy⟩⟩

structure Quadratic (F : ℝ → Wave) : Prop where
  reg : ∀ q, Reg (F q)
  moves : ∀ x : ℝ, x<0 → Tendsto (fun q => F q x) pos0 (𝓝 (F 0 x))
  estimate : ∀ L : ℝ, 0<L → ∃ C : ℝ, ∀ q, ∀ x ∈ Ioo (-L) 0, ‖F q x‖ ≤ C * (-x)^2

lemma Quadratic.sub {F G : ℝ → Wave} (f : Quadratic F) (g : Quadratic G) :
    Quadratic (fun q x => F q x - G q x) where
  reg q := (f.reg q).sub (g.reg q)
  moves x hx := (f.moves x hx).sub (g.moves x hx)
  estimate L hL := by
    obtain ⟨C,c⟩ := f.estimate L hL
    obtain ⟨B,b⟩ := g.estimate L hL
    exact ⟨C+B,fun q x hx => (norm_sub_le _ _).trans
      (by rw [add_mul];exact add_le_add (c q x hx) (b q x hx))⟩

lemma quadC (hp : Physical p P) (a : Bool) (hd : 0<d)
    (ht : Range t d D) (hi : Range (fun q => mag (i q)) d D) : Quadratic (inputC p t i a) := by
  let N : Wave := fun q => multiplier p (t q) (mag (i q))
  let U : Wave := fun x => conj (P (!a) x)
  have u : Reg U := (hp.growth (!a)).1.star
  have j := (hi.scales hd).pos
  have hn : Tendsto N pos0 (𝓝 (N 0)) :=
    (((ht.2.ofReal.pow 2).neg).mul (end_norm ht.2 ((ht.scales hd).pos 0))).mul
      (scale_mix p hi.2 (j 0))
  obtain ⟨C,w⟩ := multiplier_bound p hd D
  have s : Scales (fun q => mag (i q)) N := by
    refine ⟨⟨hi.2,hn⟩,d,max D C,hd,fun q => ⟨(hi.1 q).1,(hi.1 q).2.trans (le_max_left _ _),?_⟩⟩
    exact (w _ (ht.1 q) _ (hi.1 q)).trans (le_max_right _ _)
  have eq (q x : ℝ) (hx : x<0) : inputC p t i a q x =
      N q * exp (speed a*t q*x) * U (mag (i q)*x) * (x:ℂ)^2 := by
    rw [inputC,raw_eq hp (j q) _ hx]
    have e : -I * t q * Dyson.branchSign a = speed a * t q := by unfold speed; ring
    simp only [N,U,multiplier,vel,Dyson.leg,Bulk.external,light,plane,e]
    ring
  refine ⟨fun q => ?_,fun x hx => ?_,fun L hL => ?_⟩
  · apply ((term_reg u (j q) a (t q) (N q)).mul
      (continuous_ofReal.pow 2).continuousOn).congr
    exact eq q
  · rw [eq 0 x hx]
    exact ((scaled_point s ht.2 u a hx).mul_const ((x:ℂ)^2)).congr (fun q => (eq q x hx).symm)
  have hpD := (j 0).trans_le (hi.1 0).2
  obtain ⟨M,hM,f⟩ := local_bound hp (!a) (mul_pos hpD hL)
  refine ⟨C*M,fun q x hx => ?_⟩
  rw [eq q x hx.2,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2,norm_mul,
    norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one]
  simp only [U,norm_conj]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (show ‖N q‖ ≤ C from w _ (ht.1 q) _ (hi.1 q)))) (sq_nonneg _)
  · exact w _ (ht.1 q) _ (hi.1 q)
  · exact f _ (mul_neg_of_pos_of_neg (j q) hx.2) (by nlinarith [hx.1,(hi.1 q).2,j q])

end MWZ.ExchangeCharged
