module
public import MWZ.ExchangeCarrierLaurent
/-! The mixed hard leg through order minus two.  The extra inverse
powers control two external time derivatives in the quartic vertex. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (power_scaled)

variable {p : Model} {P : Bool → Wave} {a : Bool} {r y : ℝ → ℝ} {N : Wave} {j : ℕ}

variable {W : (ℝ → Wave) → Prop} {w : Wave}

structure Stable (W : (ℝ → Wave) → Prop) (w : Wave) : Prop where
  add : ∀ {u v}, W u → W v → W (fun q t => u q t + v q t)
  change : ∀ {u v}, W u → (∀ q t, t < 0 → u q t = v q t) → W v
  rest : ∀ {u B}, Residue u B → W u
  basis : ∀ {z : ℂ} {N : Wave}, z.re = -2 → Tendsto N pos0 (𝓝 (N 0)) →
    ∀ n, W (fun q t => N q * pw n z (w q) t)

def twist (a : Bool) (r y : ℝ → ℝ) : Wave := fun q => speed a * ↑(r q + y q)

def feed (r y : ℝ → ℝ) (N : Wave) (a : Bool) (j : ℕ) (U : Wave) (q t : ℝ) :=
  N q * exp (speed a*r q*t) * U (y q*t) * (t:ℂ)^j

lemma shift (z : ℂ) {t : ℝ} (ht : t < 0) :
    Bulk.power (z-2) t = Bulk.power z t / (t:ℂ)^2 := by
  rw [Bulk.power,Bulk.power,cpow_sub _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),cpow_ofNat,
    ofReal_neg,neg_sq]

lemma Stable.sum (h : Stable W w) {x y : Wave} {r b : ℝ → ℝ}
    (u : W (feed r b N a j x)) (v : W (feed r b N a j y)) :
    W (feed r b N a j (x+y)) := by
  apply h.change (h.add u v)
  intro q t _
  simp only [feed,Pi.add_apply,mul_add,add_mul]

variable (h : Scales y N) (dr : Tendsto r pos0 (𝓝 (r 0)))
include h
lemma Stable.term (g : Stable W (twist a r y)) (j n : ℕ) {z : ℂ} (hz : z.re = 0) (A : ℂ) :
    W (feed r y N a j (jet a z A n)) := by
  have b : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp h.limits.1
  have m : Tendsto (fun q => (y q:ℂ)^z) pos0 (𝓝 ((y 0:ℂ)^z)) :=
    ((hasDerivAt_id' (y 0:ℂ)).cpow_const (c := z) (ofReal_mem_slitPlane.mpr (h.pos 0))).continuousAt.tendsto.comp b
  let L : Wave := fun q => N q * A * (y q:ℂ)^z * (y q:ℂ)^n / (y q:ℂ)^2
  have v : Tendsto L pos0 (𝓝 (L 0)) :=
    (((h.limits.2.mul_const A).mul m).mul (b.pow n)).div (b.pow 2)
      (pow_ne_zero _ (ofReal_ne_zero.mpr (h.pos 0).ne'))
  apply g.change (g.basis (z:=z-2) (by simp [hz]) v (n+j))
  intro q t ht
  have l : exp (twist a r y q*t) = exp (speed a*r q*t)*exp (speed a*↑(y q*t)) := by
    rw [← exp_add,twist,ofReal_add,ofReal_mul]
    congr 1
    ring
  rw [pw,feed,jet,l,power_scaled (h.pos q) ht,shift _ ht]
  simp only [L,ofReal_mul,mul_pow,pow_add]
  ring

include dr
lemma Stable.tail (g : Stable W w) (a : Bool) {U : Wave} (u : Reg U)
    (b : U =O[atBot] fun t : ℝ => t⁻¹) :
    W (fun q t => N q * exp (speed a*r q*t) * U (y q*t)) := by
  obtain ⟨d,B,l,j⟩ := h.band
  obtain ⟨C,hC,f⟩ := to_uniform u b l
  apply g.rest (B:=B*(C/d))
  refine ⟨fun q => term_reg u (h.pos q) _ _ _,?_,fun _ ht => scaled_point h dr u a (ExchangeAbel.neg ht)⟩
  intro q t ht
  have z := f (y q*t) (by nlinarith [(j q).1,h.pos q])
  rw [norm_mul,norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one,mul_assoc]
  refine mul_le_mul (j q).2.2 ((le_div_iff₀ l).mpr ?_) (mul_nonneg (norm_nonneg _) (neg_pos.mpr (ExchangeAbel.neg ht)).le)
    ((norm_nonneg _).trans (j q).2.2)
  apply le_trans _ z
  rw [mul_assoc,show -(y q*t) = -t*y q by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (j q).1 (neg_pos.mpr (ExchangeAbel.neg ht)).le) (norm_nonneg _)


theorem Stable.profile (g : Stable W (twist a r y)) (hp : Physical p P) (ha : p.α ≠ 0)
    (hj : j≤2) : W (feed r y N a j (fun t => conj (P (!a) t))) := by
  obtain ⟨A,B,C,D,E,F,G,H,v⟩ := conjugate_jet hp ha a
  let L := series a p.l A B C D E F G H
  let U : Wave := fun t => conj (P (!a) t) - L t
  have z : (ix p.l).re=0 := by simp [ix]
  have u : Reg U := (hp.growth (!a)).1.star.sub (series_reg _ _ _ _ _ _ _ _ _ _)
  have n : W (feed r y N a j L) :=
    g.sum (g.sum (g.sum (g.term h j 3 (z:=0) rfl A) (g.term h j 2 (z:=0) rfl B))
      (g.sum (g.term h j 3 z C) (g.term h j 2 z D)))
      (g.sum (g.sum (g.term h j 1 (z:=0) rfl E) (g.term h j 1 z F))
        (g.sum (g.term h j 0 (z:=0) rfl G) (g.term h j 0 z H)))
  have f := g.tail (h.divide j) dr a (u.mul (continuous_ofReal.pow j).continuousOn) (degree_two v hj)
  apply g.change (g.add n f)
  intro q t _
  have yn := ofReal_ne_zero.mpr (h.pos q).ne'
  change feed _ _ _ _ _ L q t + _ * _ * (U (y q*t)*_) = _
  simp only [feed,U,Pi.pow_apply,ofReal_mul,mul_pow]
  field_simp
  ring

end MWZ.ExchangeCarrier
