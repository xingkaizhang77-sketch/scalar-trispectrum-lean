module
public import MWZ.LateLight
/-! Bounds for the actual charged, mixing and current vertices of the rotated theory.
The branch sum is used only when all adjacent propagators are independent of that sign. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {C U V : ℝ} {p : Model} {k j : Vec}
abbrev EndPt := Bool → ℂ
structure Leaf (z U : ℝ) (f : EndPt) : Prop where
  pos : 0 ≤ U
  bound : ∀ a, ‖f a‖ ≤ U
  cancel : ‖∑ a : Bool, f a‖ ≤ U*z^8

lemma Leaf.mono {f : EndPt} (h : Leaf x U f) (e : U ≤ V) : Leaf x V f :=
  ⟨h.pos.trans e,fun a => (h.bound a).trans e,
    h.cancel.trans (mul_le_mul_of_nonneg_right e (by positivity))⟩

lemma small {f : EndPt} (hu : 0 ≤ U) (hx : 0 ≤ x) (h : x ≤ 1)
    (b : ∀ a, ‖f a‖ ≤ U*x^8) : Leaf x (2*U) f := by
  refine ⟨by positivity,fun a => (b a).trans ?_,?_⟩
  · exact (mul_le_of_le_one_right hu (pow_le_one₀ hx h)).trans (by linarith)
  rw [Fintype.sum_bool]
  exact (norm_add_le _ _).trans ((add_le_add (b _) (b _)).trans (le_of_eq (by ring)))

lemma signed {f : EndPt} (c : ℂ) (hu : 0 ≤ U) (b : ∀ a, ‖f a‖ ≤ U)
    (h : ‖f true - f false‖ ≤ U*x^8) :
    Leaf x (‖c‖*U) (fun a => I * MWZ.sign a * c * f a) := by
  refine ⟨by positivity,?_,?_⟩
  · intro a
    have j := mul_le_mul_of_nonneg_left (b a) (norm_nonneg c)
    cases a <;> simpa [MWZ.sign] using j
  rw [Fintype.sum_bool,show I*MWZ.sign true*c*f true+I*MWZ.sign false*c*f false =
    I*c*(f true-f false) by simp [MWZ.sign];ring,norm_mul,norm_mul,norm_I,one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma phase_size (q : Bool) (c : ℂ) (l t : ℝ) :
    ‖charge q (c*Modes.osc l (-t))‖ = ‖c‖ := by
  cases q <;> simp [charge,Modes.osc,ix,norm_exp]

def direct (p : Model) (q : Bool) (x : Option Bool) (k j : Vec) (t : ℝ) : EndPt :=
  fun b => ins p (.charged q x k j) b t *
    (external k (timeFlag x) b t * external j (timeFlag x) b t)
def mix (p : Model) (q e : Bool) (k : Vec) (t : ℝ) : EndPt :=
  fun b => ins p (.mixing q e) b t * external k e b t
def mid (p : Model) (k : Vec) (t : ℝ) : EndPt :=
  fun b => ins p .current b t * external k true b t
def costA (p : Model) (L D C : ℝ) :=
  ‖-(p.α:ℂ)/(2*(p.Λ:ℂ)^2)‖*(2*C^2) +
    2*(‖(1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2‖*L^2*(D^2+1)*C^2)
def costM (p : Model) (L C : ℝ) :=
  ‖-I*p.α/(p.Λ:ℂ)‖*C + 2*(‖-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ)‖*L*C)
def costV (p : Model) (L C : ℝ) :=
  ‖-2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ)‖*L*C

lemma signedNorm (p : Model) (s : Source) (a : Bool) (t : ℝ) :
    ‖ins p s a t‖ = ‖factor p t s‖ := by cases a <;> simp [ins,MWZ.sign]

lemma dotSize (hd : 0 < d) (h : Band d D k) (j' : Band d D j) :
    |scalar k j| ≤ D^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k j
  have z : (scalar k j)^2 ≤ (mag k * mag j)^2 := by
    rw [mul_pow,mag_square,mag_square]
    simpa [scalar,sq] using e
  have hk := hd.trans_le h.1
  have hj := hd.trans_le j'.1
  apply le_trans (b := mag k * mag j)
  · exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  rw [sq]
  exact mul_le_mul h.2 j'.2 hj.le (hk.trans_le h.2).le

variable {t : ℝ}
lemma direct_ok (l : 0 < L) (hd : 0 < d) (u : Legs L d D C)
    (h : Band d D k) (v : Band d D j) (ht : t ∈ Ico (-L) 0) (p : Model) (q : Bool) (x : Option Bool) :
    Leaf (r L t) (costA p L D C) (direct p q x k j t) := by
  have hc := u.pos
  cases x with
  | none =>
    let f : EndPt := fun b => external k false b t * external j false b t
    have a (b : Bool) : ‖f b‖ ≤ 2*C^2 := by
      unfold f
      rw [norm_mul]
      exact (mul_le_mul (u.size _ h t ht _ b) (u.size _ v t ht _ b) (norm_nonneg _) hc).trans
        (by nlinarith [sq_nonneg C])
    have z : ‖f true - f false‖ ≤ (2*C^2)*r L t^8 := by
      rw [show f true - f false = external k false true t *
        (external j false true t - external j false false t) +
        (external k false true t - external k false false t) * external j false false t by unfold f;ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      apply (add_le_add (mul_le_mul (u.size _ h _ ht false true) (u.diff _ v _ ht) (norm_nonneg _) hc)
        (mul_le_mul (u.diff _ h _ ht) (u.size _ v _ ht false false) (norm_nonneg _) (by positivity))).trans
      exact le_of_eq (by ring)
    apply (signed (charge q (-p.α/(2*(p.Λ:ℂ)^2) * Modes.osc p.l (-t))) (by positivity) a z).mono
    rw [phase_size,costA]
    exact le_add_of_nonneg_right (by positivity)
  | some e =>
    unfold costA
    apply Leaf.mono _ (le_add_of_nonneg_left (by positivity))
    apply small (by positivity) (rp l ht.2).le (ru l ht)
    intro b
    have g : ‖if e then (scalar k j:ℂ) else 1‖ ≤ D^2+1 := by
      cases e
      · simp [sq_nonneg]
      · simp only [↓reduceIte,norm_real,Real.norm_eq_abs]
        exact (dotSize hd h v).trans (le_add_of_nonneg_right zero_le_one)
    unfold direct
    rw [norm_mul,signedNorm,factor,norm_mul,phase_size,fac,norm_mul,norm_neg,norm_pow,norm_real,
      Real.norm_eq_abs,abs_of_neg ht.2,r4 l ht.2,norm_mul]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g (by positivity)) (norm_nonneg _))
      (mul_le_mul (u.size _ h _ ht _ b) (u.size _ v _ ht _ b) (norm_nonneg _) hc)
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)

lemma mix_ok (l : 0 < L) (u : Legs L d D C) (h : Band d D k) (ht : t ∈ Ico (-L) 0)
    (p : Model) (q e : Bool) : Leaf (r L t) (costM p L C) (mix p q e k t) := by
  have hc := u.pos
  cases e
  · apply (signed (charge q (-I*p.α/(p.Λ:ℂ) * Modes.osc p.l (-t))) hc
      (u.size k h t ht false) (u.diff k h t ht)).mono
    rw [phase_size,costM]
    exact le_add_of_nonneg_right (by positivity)
  · unfold costM
    apply Leaf.mono _ (le_add_of_nonneg_left (by positivity))
    apply small (by positivity) (rp l ht.2).le (ru l ht)
    intro b
    unfold mix
    rw [norm_mul,signedNorm,factor,norm_mul,phase_size,norm_neg,norm_real,Real.norm_eq_abs,
      abs_of_neg ht.2,r4 l ht.2]
    apply (mul_le_mul_of_nonneg_left (u.deriv _ h t ht b) (by positivity)).trans
    exact le_of_eq (by ring)

lemma mid_ok (l : 0 < L) (u : Legs L d D C) (h : Band d D k) (ht : t ∈ Ico (-L) 0)
    (p : Model) (b : Bool) : ‖mid p k t b‖ ≤ costV p L C*r L t^8 := by
  unfold mid
  rw [norm_mul,signedNorm,factor,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,
    abs_of_neg ht.2,r4 l ht.2]
  apply (mul_le_mul_of_nonneg_left (u.deriv _ h t ht b) (by positivity)).trans
  exact le_of_eq (by unfold costV; ring)
end MWZ.Window.Late
