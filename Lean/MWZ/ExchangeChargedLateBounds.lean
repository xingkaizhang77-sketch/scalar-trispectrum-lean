module
public import MWZ.ExchangeChargedLine
public import MWZ.BDEnvelope

/-! Local estimates for a charged pair with a moving hard triangle.
The common constant term of the two light legs cancels between the SK
branches, gaining two powers of time at the upper endpoint. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum Clock.BD.Schlafli

def Range (h : ℝ → ℝ) (d D : ℝ) : Prop :=
  (∀ q, d ≤ h q ∧ h q ≤ D) ∧ Tendsto h pos0 (𝓝 (h 0))

def difference (p : Model) (a : Bool) (h t u : ℝ) :=
  InIn.density (leftMode p a h)
    (fun y => Attach.sourceB p h t u a y - Attach.sourceB p h t u (!a) y)

def gap (p : Model) (a : Bool) (h t u x : ℝ) :=
  ∫ y in Ioc x 0, difference p a h t u y

def late (p : Model) (a : Bool) (h t u x : ℝ) :=
  leftMode p a h x * (∫ y in (-1:ℝ)..x, InIn.density (rightMode p a h) (Attach.sourceB p h t u a) y) +
  rightMode p a h x * (gap p a h t u x -
    ∫ y in (-1:ℝ)..x, InIn.density (leftMode p a h) (Attach.sourceB p h t u (!a)) y)

variable {L x r t u d D C : ℝ}
open MWZ.Window.Late in
lemma legBound (hd : 0<d) (hl : 0<L) (b : Window.Late.Legs L d D C)
    (ht : d ≤ t ∧ t ≤ D) (hx : x ∈ Ico (-L) 0) (a : Bool) :
    ‖(Dyson.leg t a).f x‖ ≤ C ∧ ‖(Dyson.leg t a).v x‖ ≤ C ∧
    ‖(Dyson.leg t a).f x - (Dyson.leg t (!a)).f x‖ ≤ C/L^2 * (-x)^2 := by
  have hh := hd.trans_le ht.1
  have k := Triad.radial hh
  have g : Band d D (Triad.ray t) := by simpa only [Band,k] using ht
  have y := hh.trans_eq k.symm
  have s := b.size _ g x hx false a
  have z := b.size _ g x hx true a
  have h := b.diff _ g x hx
  rw [Attach.light _ y,k] at s
  rw [Attach.slope _ y _ hx.2,k] at z
  rw [Attach.light _ y,Attach.light _ y,k] at h
  have j : C/L^2 * (-x)^2 = C*Window.Late.r L x^8 := by rw [r4 hl hx.2]; field_simp
  rw [j]
  refine ⟨s,z,?_⟩
  cases a
  · rw [norm_sub_rev]; exact h
  · exact h

lemma dotBound (hd : 0<d) (hr : d ≤ r ∧ r ≤ D) (ht : d ≤ t ∧ t ≤ D)
    (hu : d ≤ u ∧ u ≤ D) : ‖Bulk.dot t u r‖ ≤ 3*D^2 := by
  have h (y : ℝ) (hy : d ≤ y ∧ y ≤ D) : ‖(y:ℂ)^2‖ ≤ D^2 := by
    rw [norm_pow,norm_real,Real.norm_of_nonneg (hd.trans_le hy.1).le]
    exact pow_le_pow_left₀ (hd.trans_le hy.1).le hy.2 _
  rw [Bulk.dot,norm_div,Complex.norm_ofNat]
  have w := (norm_sub_le ((r:ℂ)^2-t^2) ((u:ℂ)^2)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (h r hr) (h t ht))) (h u hu))
  linarith [sq_nonneg D]

theorem source_bound (p : Model) (hd : 0<d) (hD : 0<D) (hl : 0<L) :
    ∃ S : ℝ, 0≤S ∧ ∀ {r t u : ℝ}, (d ≤ r ∧ r ≤ D) → (d ≤ t ∧ t ≤ D) → (d ≤ u ∧ u ≤ D) →
      ∀ x ∈ Ico (-L) 0, ∀ a : Bool, ‖Attach.sourceB p r t u a x‖ ≤ S ∧
        ‖Attach.sourceB p r t u a x - Attach.sourceB p r t u (!a) x‖ ≤ S * (-x)^2 := by
  obtain ⟨C,b⟩ := Late.legs hl hd hD
  have hc := b.pos
  let J := ‖2 * Attach.d p * Attach.bg p‖ * (C*C + 3*D^2*C*C)
  have hj : 0≤J := by unfold J; positivity
  refine ⟨C*C + J*L^2 + 2*(C/L^2*C + J),by positivity,?_⟩
  intro r t u hr ht hu x hx a
  have f := legBound hd hl b ht hx
  have g := legBound hd hl b hu hx
  let P (a : Bool) := (Dyson.leg t a).f x * (Dyson.leg u a).f x
  let Q (a : Bool) := 2 * Attach.d p * Attach.bg p *
    Bulk.cross (Dyson.leg t a) (Dyson.leg u a) (Bulk.dot t u r) x
  have δ (a : Bool) : ‖Q a‖ ≤ J * (-x)^2 := by
    have k := dotBound hd hr ht hu
    have h := (norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le (f a).2.1 (g a).2.1)
        (norm_mul_le_of_le (norm_mul_le_of_le k (f a).1) (g a).1))
    rw [show J * (-x)^2 = ‖2 * Attach.d p * Attach.bg p‖ * ((-x)^2 * (C*C + 3*D^2*C*C)) by
      unfold J; ring]
    unfold Q Bulk.cross InIn.contraction
    rw [norm_mul,norm_mul (-(x:ℂ)^2),norm_neg,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (norm_nonneg _)
  have w : ‖Bulk.power (ix p.l) x‖ = 1 := amp_unit p.l (neg_pos.mpr hx.2)
  change ‖_ * (-P a + Q a)‖ ≤ _ ∧
    ‖Bulk.power (ix p.l) x * (-P a + Q a) - Bulk.power (ix p.l) x * (-P (!a) + Q (!a))‖ ≤ _
  rw [norm_mul,w,one_mul,← mul_sub,norm_mul,w,one_mul]
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_neg]
    have c : (-x)^2 ≤ L^2 := pow_le_pow_left₀ (neg_nonneg.mpr hx.2.le) (by linarith [hx.1]) 2
    exact (add_le_add (norm_mul_le_of_le (f a).1 (g a).1)
      ((δ a).trans (mul_le_mul_of_nonneg_left c hj))).trans (le_add_of_nonneg_right (by positivity))
  have m : ‖P a - P (!a)‖ ≤ 2*(C/L^2*C) * (-x)^2 := by
    have e : P a - P (!a) =
        ((Dyson.leg t a).f x - (Dyson.leg t (!a)).f x) * (Dyson.leg u a).f x +
        (Dyson.leg t (!a)).f x * ((Dyson.leg u a).f x - (Dyson.leg u (!a)).f x) := by
      unfold P; ring
    rw [e]
    exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of_le (f a).2.2 (g a).1)
      (norm_mul_le_of_le (f (!a)).1 (g a).2.2))).trans (by apply le_of_eq; ring)
  rw [show -P a + Q a - (-P (!a) + Q (!a)) = -(P a - P (!a)) + (Q a - Q (!a)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  apply (add_le_add m ((norm_sub_le _ _).trans (add_le_add (δ a) (δ (!a))))).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C,mul_nonneg hj (sq_nonneg L)]) (sq_nonneg _)

lemma field_bound (p : Model) :
    ∃ M : ℝ, 0≤M ∧ ∀ a : Bool, ∀ r : ℝ, 0<r → ∀ x : ℝ, x<0 →
      ‖leftMode p a r x‖ ≤ M * (-x)^(3/2:ℝ) ∧ ‖rightMode p a r x‖ ≤ M * (-x)^(3/2:ℝ) := by
  obtain ⟨M,hM,b⟩ := global_bound (Action.mu_pos p.principal).ne'
  refine ⟨M,hM,?_⟩
  intro a r hr x hx
  have z : ‖BD.Schlafli.mode r p.m x‖ ≤ M * (-x)^(3/2:ℝ) := by
    rw [BD.Schlafli.mode,norm_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx),mul_comm]
    have k := (b _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hx)).1
    rw [neg_mul] at k; norm_num
    exact mul_le_mul_of_nonneg_right k (Real.rpow_nonneg (neg_pos.mpr hx).le _)
  cases a <;> simp only [leftMode,rightMode,ite_true,Bool.false_eq_true,ite_false,
    norm_neg,norm_mul,norm_I,one_mul,RCLike.norm_conj] <;> exact ⟨z,z⟩

def body (p : Model) (a i j : Bool) (r t u : ℝ) :=
  InIn.density (if i then leftMode p a r else rightMode p a r) (Attach.sourceB p r t u j)

theorem density_bounds (p : Model) (hd : 0<d) (hD : 0<D) (hl : 0<L) :
    ∃ S : ℝ, 0≤S ∧ ∀ {r t u : ℝ}, (d ≤ r ∧ r ≤ D) → (d ≤ t ∧ t ≤ D) → (d ≤ u ∧ u ≤ D) →
      ∀ x ∈ Ico (-L) 0, ∀ a : Bool,
      ‖difference p a r t u x‖ ≤ S * (-x)^(-1/2:ℝ) ∧
      ∀ i j : Bool, ‖body p a i j r t u x‖ ≤ S * (-x)^(-5/2:ℝ) := by
  obtain ⟨M,hM,g⟩ := field_bound p
  obtain ⟨S,hS,b⟩ := source_bound p hd hD hl
  refine ⟨M*S,by positivity,?_⟩
  intro r t u hr ht hu x hx a
  have z := g a r (hd.trans_le hr.1) x hx.2
  have y := b hr ht hu x hx
  have k := neg_pos.mpr hx.2
  constructor
  · rw [difference,InIn.density,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
    apply (div_le_div_of_nonneg_right (norm_mul_le_of_le z.1 (y a).2) (by positivity : 0≤(-x)^4)).trans
    have m : (-x)^(3/2:ℝ) * (-x)^2 / (-x)^4 = (-x)^(-1/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add k,← Real.rpow_sub k]
      norm_num
    rw [← m]
    exact le_of_eq (by ring)
  · intro i j
    have b : ‖(if i then leftMode p a r else rightMode p a r) x‖ ≤ M * (-x)^(3/2:ℝ) := by
      split
      · exact z.1
      · exact z.2
    rw [body,InIn.density,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
    apply (div_le_div_of_nonneg_right (norm_mul_le_of_le b (y j).1) (by positivity : 0≤(-x)^4)).trans
    have m : (-x)^(3/2:ℝ) / (-x)^4 = (-x)^(-5/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_sub k]
      norm_num
    rw [← m]
    exact le_of_eq (by ring)

end MWZ.ExchangeCharged
