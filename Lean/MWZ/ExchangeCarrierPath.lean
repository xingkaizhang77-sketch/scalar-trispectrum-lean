module
public import MWZ.ExchangeCarrierC
/-! Terminal limits for sums of hard currents on a conserving
path. The finite band is used only in constructing representatives
of germs at zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate

variable {p : Model} {P : Bool → Wave} {a : Bool} {r y : ℝ → ℝ} {N : Wave}
  {U V : ℝ → Wave} {w : Wave} {j : ℕ} {X Y : Wave}

lemma outerStable (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (d : ExchangeCharged.Phase w) (hn : w 0≠0) :
    Stable (fun Z => Matched p P a (fromCurrent Z)) w where
  add s t := by
    apply (s.plus t).congr
    intros
    simp only [fromCurrent,mul_add,add_div]
  change s H := by
    apply s.congr
    intro q e t ht
    rw [fromCurrent,fromCurrent,H _ _ (ExchangeAbel.neg ht)]
  rest s := residue_matched hp a s
  basis {z N} hz hN n := by
    apply (mono_matched hp ha a n (z:=z+2) (by simp [hz]) d.imag d.moves hn hN).congr
    intro q e t ht
    have h₁ := ExchangeAbel.neg ht
    have h := ofReal_ne_zero.mpr h₁.ne
    have z' : Bulk.power z t = Bulk.power (z+2) t / (t:ℂ)^2 := by
      simpa using shift (z+2) h₁
    simp only [mono,fromCurrent,pw,z',ExchangeAbel.freq,InIn.damping,ofReal_neg,add_mul,exp_add,
      pow_add,neg_mul,mul_neg,neg_neg]
    field_simp
    ring

structure Regular (p : Model) (P : Bool → Wave) (a : Bool) (U : ℝ → Wave) : Prop where
  past : Matched p P a (fromCurrent U)
  reg : ∀ q, Reg (U q)
  bdd : ∃ C, ∀ q t, t ∈ late → ‖U q t‖ ≤ C
  moves : ∀ t ∈ late, Tendsto (fun q => U q t) pos0 (𝓝 (U 0 t))

lemma Regular.sum (b : Regular p P a U) (d : Regular p P a V) : Regular p P a (U+V) := by
  obtain ⟨C,c⟩ := b.bdd
  obtain ⟨F,f⟩ := d.bdd
  refine ⟨(b.past.plus d.past).congr ?_, fun q => (b.reg q).add (d.reg q),
    ⟨C+F,fun q t ht => (norm_add_le _ _).trans (add_le_add (c q t ht) (f q t ht))⟩,
    fun t ht => (b.moves t ht).add (d.moves t ht)⟩
  intros
  simp only [Pi.add_apply,fromCurrent,mul_add,add_div]

lemma regular (hp : Physical p P) (ha : p.α≠0) (a : Bool) (h : Scales y N)
    (dr : Tendsto r pos0 (𝓝 (r 0))) (hr : 0<r 0) (hj : j≤2) :
    Regular p P a (feed r y N a j (fun t => conj (P (!a) t))) := by
  have k : twist a r y 0 ≠ 0 := mul_ne_zero
    (by cases a <;> simp [speed,Dyson.branchSign]) (ofReal_ne_zero.mpr (add_pos hr (h.pos 0)).ne')
  obtain ⟨d,B,l,f⟩ := h.band
  have g : 0<B := (h.pos 0).trans_le (f 0).2.1
  obtain ⟨C,_,c⟩ := local_bound hp (!a) g
  have u : Reg (fun t => conj (P (!a) t)) := (hp.growth (!a)).1.star
  refine ⟨(outerStable hp ha a (phase_twist a dr h.limits.1) k).profile h dr hp ha hj,
    fun q => (term_reg u (h.pos q) _ _ _).mul (continuous_ofReal.pow j).continuousOn,
    ⟨B*C,?_⟩, fun t ht => (scaled_point h dr u a ht.2).mul_const _⟩
  intro q t ht
  have v : ‖(t:ℂ)^j‖≤1 := by
    rw [norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
    exact pow_le_one₀ (neg_pos.mpr ht.2).le (by linarith [ht.1])
  rw [feed,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) v).trans
  rw [norm_mul,norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one,norm_conj]
  exact mul_le_mul (f q).2.2 (c _ (mul_neg_of_pos_of_neg (h.pos q) ht.2)
    (by nlinarith [ht.1,(f q).2.1,h.pos q])) (norm_nonneg _) g.le

def Reaches (p : Model) (P : Bool → Wave) (a : Bool) (U : ℝ → Wave) (X : Wave) : Prop :=
  ∃ H, Regular p P a H ∧ U =ᶠ[pos0] H ∧ X = H 0

lemma Reaches.sum (b : Reaches p P a U X) (d : Reaches p P a V Y) :
    Reaches p P a (U+V) (X+Y) := by
  obtain ⟨_,g,r,rfl⟩ := b
  obtain ⟨_,h,t,rfl⟩ := d
  exact ⟨_,g.sum h,r.add t,rfl⟩

lemma Reaches.read (hp : Physical p P) (ha : p.α ≠ 0) (b : Reaches p P a U X) :
    Result p P a (fromCurrent U) (fromCurrent (fun _ => X) 0) := by
  obtain ⟨_,g,h,rfl⟩ := b
  obtain ⟨C,c⟩ := g.bdd
  apply (apply_matched hp ha g.past (finalTime g.reg c g.moves)).congr
  filter_upwards [h] with q w
  funext e t
  simp [fromCurrent,w]

theorem reaches (hp : Physical p P) (ha : p.α≠0) (a : Bool) (hj : j≤2)
    {R Y : ℝ} {c : ℂ} (hr : 0<R) (hy : 0<Y)
    (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) (dn : Tendsto N pos0 (𝓝 c)) :
    Reaches p P a (feed r y N a j (fun t => conj (P (!a) t)))
      (feed (fun _ => R) (fun _ => Y) (fun _ => c) a j (fun t => conj (P (!a) t)) 0) := by
  let B := Y + ‖c‖ + 1
  have g : Y < B := by unfold B; linarith [norm_nonneg c]
  have l : ‖c‖ < B := by unfold B; linarith
  let s := {q : ℝ | y q ∈ Icc (Y/2) B ∧ ‖N q‖≤B}
  have hs : s ∈ pos0 :=
    (dy.eventually (Icc_mem_nhds (half_lt_self hy) g)).and (dn.norm.eventually (ge_mem_nhds l))
  have u : Scales (safe s y Y) (safe s N c) := by
    refine ⟨⟨safe_limit hs dy,safe_limit hs dn⟩,Y/2,B,half_pos hy,?_⟩
    intro q
    unfold safe
    split
    · rename_i b
      exact ⟨b.1.1.1,b.1.1.2,b.1.2⟩
    exact ⟨(half_lt_self hy).le,g.le,l.le⟩
  refine ⟨_,regular hp ha a u (safe_limit hs dr) (by rwa [safe_zero]) hj,?_,?_⟩
  · filter_upwards [hs,self_mem_nhdsWithin] with q v m
    funext t
    simp [feed,safe,v,(mem_Ioi.mp m).ne']
  funext t
  simp only [feed,safe_zero]

end MWZ.ExchangeCarrier
