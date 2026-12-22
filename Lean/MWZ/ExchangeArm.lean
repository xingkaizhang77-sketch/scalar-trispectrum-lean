module
public import MWZ.ExchangeBoxEnvelope
public import MWZ.ExchangeDirect

/-! Squeezed derivative and mixed vertices. The hard mixing sign is
summed inside the integral. The full soft line is evaluated with both
time endpoints already removed. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.Window.Late MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeBox
open MWZ.Tilt (Degree)
variable {p : Model} {P : Bool → Wave} {v e L d D : ℝ} {i j : Vec}

lemma small_charge {C t : ℝ} (l : 0<L) (hd : 0<d) (u : Window.Late.Legs L d D C)
    (h : Band d D i) (w : Band d D j) (ht : t ∈ Ico (-L) 0) (p : Model) (z b : Bool) :
    ‖Window.Late.direct p true (some z) i j t b‖ ≤ costA p L D C*r L t^8 := by
  have hc := u.pos
  have g : ‖if z then (scalar i j:ℂ) else 1‖ ≤ D^2+1 := by
    cases z
    · simp [sq_nonneg]
    · simp only [↓reduceIte,norm_real,Real.norm_eq_abs]
      exact (dotSize hd h w).trans (le_add_of_nonneg_right zero_le_one)
  unfold Window.Late.direct
  rw [norm_mul,signedNorm,Window.factor,norm_mul,phase_size,fac,norm_mul,norm_neg,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_neg ht.2,r4 l ht.2,norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left g (by positivity)) (norm_nonneg _))
    (mul_le_mul (u.size _ h _ ht _ b) (u.size _ w _ ht _ b) (norm_nonneg _) hc)
    (by positivity) (by positivity)).trans
  have c : 0 ≤ ‖(1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2‖*L^2*(D^2+1)*C^2*r L t^8 := by positivity
  unfold costA
  have a : 0 ≤ ‖-(p.α:ℂ)/(2*(p.Λ:ℂ)^2)‖*(2*C^2)*r L t^8 := by positivity
  linarith

def derivative (p : Model) (i j : Vec) (z b : Bool) : Times 1 → ℂ :=
  Split.direct p i j true (some z) ![b]

def mixing (p : Model) (i j : Vec) (z b : Bool) (t : Times 2) :=
  ∑ a : Bool, Split.mixed p i j true z ![b,a] t

lemma derivative_eq (p : Model) (i j : Vec) (z b : Bool) (t : Times 1) :
    derivative p i j z b t = 2*Window.Late.direct p true (some z) i j (t 0) b := by
  simp only [derivative,Split.direct,Window.Late.direct,Matrix.cons_val_zero]
  ring

lemma mixing_eq (p : Model) (i j : Vec) (z b : Bool) (t : Times 2) :
    mixing p i j z b t = Window.Late.half p.m (mag j) (t 0) (t 1)
    (mid p i (t 0)) (Window.Late.mix p true z j (t 1)) b := by
  rw [mixing,Window.Late.half,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ins _ _ b _ * ins _ _ a _ * Window.external _ _ b _ * Window.external _ _ a _ *
        rline _ (t 0) (t 1) b a = _
  unfold mid Window.Late.mix
  ring

lemma range2 (hi : 0<mag i) (hj : 0<mag j) :
    ∃ d D, 0<d ∧ 0<D ∧ Band d D i ∧ Band d D j :=
  ⟨min (mag i) (mag j),max (mag i) (mag j),lt_min hi hj,hi.trans_le (le_max_left _ _),
    ⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩

variable (hp : Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (hj : 0<mag j)
include hp ha hi hj
lemma derivative_over (z b : Bool) :
    Over (fun t k => derivative p i j z b t * centered p b (t 0) k) := by
  obtain ⟨m,D,hm,hD,h,w⟩ := range2 hi hj
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  refine ⟨8,_,(Degree.const A).mul (Tilt.arm_degrees R m D).1,?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l hm hD
  have y := small_charge l hm U h w (ht 0) p z b
  have c := (direct_ok l hm U h w (ht 0) p true (some z)).pos
  rw [derivative_eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num)) (G L hl _ (ht 0).2 k hk)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans y))).trans
  simp only [majorant,Fin.prod_univ_one,Tilt.armA,Profile.leftCost]
  have a := (rp l (ht 0).2).le
  calc
    _ = A * (2*costA p L D (legCost m D R.a R.b L)*L^2)*r L (t 0)^14 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a (ru l (ht 0)) (by decide))
      (by positivity)

lemma mixing_over (z b : Bool) :
    Over (fun t k => mixing p i j z b t * centered p b (t 0) k) := by
  obtain ⟨m,D,hm,hD,h,w⟩ := range2 hi hj
  obtain ⟨R⟩ := available p
  obtain ⟨A,hA,G⟩ := exact_bound hp ha b
  refine ⟨11,_,(Degree.const A).mul (Tilt.arm_degrees R m D).2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro L hl t ht
  have l : 0<L := by linarith
  have U := all_legs R.ha R.j R.hb R.k l hm hD
  have := U.pos
  have y := arm l (all_hard R.h R.hv l) (by positivity) hj (ht 0) (ht 1)
    (by unfold costV;positivity) (mid_ok l U h (ht 0) p)
    (mix_ok l U w (ht 1) p true z) b
  rw [mixing_eq,norm_mul]
  apply (mul_le_mul y (G L hl _ (ht 0).2 k hk) (norm_nonneg _) ((norm_nonneg _).trans y)).trans
  simp only [majorant,Fin.prod_univ_two,Tilt.armB,Profile.armCost]
  exact le_of_eq (by ring)
omit hi hj in
lemma generic {n : ℕ} (r : Fin n) (B : Times n → ℂ) (b : Bool)
    (regular : ∀ w, ContinuousOn B (box w n))
    (a : Over (fun t k => B t * centered p b (t r) k)) (hv : v^2=p.m^2) (he : 0<e) :
    AtEnds e v (fun t k => B t * centered p b (t r) k)
      (fun t => B t * Attach.wave p v (t r)) := by
  apply integrate_first he a
  · obtain ⟨_,_,_,u⟩ := soft hp ha b r
    filter_upwards [u] with k hk
    exact fun w => (regular w).mul (hk.1 w)
  intro t ht
  apply ((Triad.coefficient hp ha hv b (ht r)).const_mul (B t)).congr
  intro k
  unfold Triad.sample
  ring

def PairEnds (p : Model) (i j : Vec) (v e : ℝ) : Prop :=
  ∀ z b : Bool,
    AtEnds e v (fun t k => derivative p i j z b t * centered p b (t 0) k)
      (fun t => derivative p i j z b t * Attach.wave p v (t 0)) ∧
    AtEnds e v (fun t k => mixing p i j z b t * centered p b (t 0) k)
      (fun t => mixing p i j z b t * Attach.wave p v (t 0))

theorem both (hv : v^2=p.m^2) (he : 0<e) : PairEnds p i j v e := by
  intro z b
  exact ⟨generic hp ha 0 _ b (fun w => Split.direct_reg w p i j true (some z) ![b])
      (derivative_over hp ha hi hj z b) hv he,
    generic hp ha 0 _ b (fun w => continuousOn_finsetSum _ (fun a _ =>
      Split.mix_reg w p i j hj true z ![b,a])) (mixing_over hp ha hi hj z b) hv he⟩
end MWZ.ExchangeArm
