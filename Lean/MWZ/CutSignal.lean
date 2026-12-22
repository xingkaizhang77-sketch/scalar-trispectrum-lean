module
public import MWZ.CutRay
/-! The iε integrals of both physical branches at each end, with the
couplings inside the integrals. Include both local commutator tests. -/
open Complex MeasureTheory Filter Set Clock Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open Original.Bridge MWZ.Window.Split
variable (p q : End) (a b : ℝ)

def pair (j k : ℂ) : InIn.Reg := fun e r => raw p j e r * conj (raw q k e r)
def channel : InIn.Reg := fun e r =>
  a*pair p q I I e r + b*pair p q (-I) (-I) e r +
  (-a:ℂ)*pair p q I (-I) e r + (-b:ℂ)*pair p q (-I) I e r

theorem pair_limit (j k : ℂ) (hj : branch j) (hk : branch k) :
    Evaluates (pair p q j k) (p.answer j * conj (q.answer k)) :=
  (evaluate p hj).mul (evaluate q hk).bar

theorem difference :
    Evaluates (fun e r => channel p q a b e r - InIn.channel p q a b e r) 0 := by
  have h := ((((pair_limit p q I I (.inl rfl) (.inl rfl)).scale a).add
    ((pair_limit p q (-I) (-I) (.inr rfl) (.inr rfl)).scale b)).add
    ((pair_limit p q I (-I) (.inl rfl) (.inr rfl)).scale (-a:ℂ))).add
    ((pair_limit p q (-I) I (.inr rfl) (.inl rfl)).scale (-b:ℂ))
  have g := ((((integrate p q I I (.inl rfl) (.inl rfl)).scale a).add
    ((integrate p q (-I) (-I) (.inr rfl) (.inr rfl)).scale b)).add
    ((integrate p q I (-I) (.inl rfl) (.inr rfl)).scale (-a:ℂ))).add
    ((integrate p q (-I) I (.inr rfl) (.inl rfl)).scale (-b:ℂ))
  have t := h.add (g.scale (-1))
  rw [neg_one_mul,add_neg_cancel] at t
  exact t.congr fun _ _ _ _ => by rw [neg_one_mul,← sub_eq_add_neg]; rfl

def four (l m L : ℝ) (X : ℂ) : InIn.Reg := fun e r =>
  let A := normSq (BD.late m)
  let B := normSq (BD.late (-m))
  let z := conj (BD.late (-m))*BD.late m*X
  let T := cis ((l-m)*L)*channel p p A B e r +
    cis ((l+m)*L)*channel q q B A e r +
    (cis (l*L)*z)*channel q p 1 1 e r +
    (cis (l*L)*conj z)*channel p q 1 1 e r
  T + conj T

lemma transfer (l m L : ℝ) (X B z : ℂ)
    (h : Evaluates (fun e r => B * BD.exchangeEnds p q l m L X e r) z) :
    Evaluates (fun e r => B * four p q l m L X e r) z := by
  let d := normSq (BD.late m)
  let f := normSq (BD.late (-m))
  let u := conj (BD.late (-m))*BD.late m*X
  have a := ((((difference p p d f).scale (cis ((l-m)*L))).add
    ((difference q q f d).scale (cis ((l+m)*L)))).add
    ((difference q p 1 1).scale (cis (l*L)*u))).add
    ((difference p q 1 1).scale (cis (l*L)*conj u))
  have t := h.add ((a.add a.bar).scale B)
  simp only [mul_zero,add_zero,map_zero] at t
  apply t.congr
  intro e r hr hr'
  simp only [four,BD.exchangeEnds,inin_eq _ _ _ _ _ _ _ hr hr',d,f,u,map_add,map_mul,map_sub]
  ring

def ordered (l m L : ℝ) (X : ℂ) (j : ℕ) (h : ℝ) : InIn.Reg := fun e r =>
  let d := normSq (BD.late m)
  let f := normSq (BD.late (-m))
  let t := cis ((l-m)*L)*Ordered.orderedTail p j d f h e r +
           cis ((l+m)*L)*Ordered.orderedTail q j f d h e r
  four p q l m L X e r + (t + conj t)

theorem with_order (l m L : ℝ) (X : ℂ) (j : ℕ) (B z : ℂ)
    (h : Evaluates (fun e r => B * BD.exchangeEnds p q l m L X e r) z) :
    Ordered.EvaluatesOrdered (fun h e r => B * ordered p q l m L X j h e r) z := by
  let a := normSq (BD.late m)
  let b := normSq (BD.late (-m))
  obtain ⟨P,hP,tP⟩ := Ordered.orderedTail_zero p j a b
  obtain ⟨Q,hQ,tQ⟩ := Ordered.orderedTail_zero q j b a
  let E := fun h => cis ((l-m)*L)*P h + cis ((l+m)*L)*Q h
  refine ⟨fun h => z+B*(E h+conj (E h)),?_,?_⟩
  · intro x hx
    have u := ((hP x hx).scale (cis ((l-m)*L))).add ((hQ x hx).scale (cis ((l+m)*L)))
    apply ((transfer p q l m L X B z h).add ((u.add u.bar).scale B)).congr
    intro e r _ _
    simp only [ordered,mul_add,a,b]
  · have tE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      simpa [E] using ((tP.const_mul (cis ((l-m)*L))).add (tQ.const_mul (cis ((l+m)*L))))
    have tC : Tendsto (fun h => conj (E h)) (𝓝[>] 0) (𝓝 (conj (0:ℂ))) :=
      (continuous_star.continuousAt.tendsto.comp tE)
    simpa using (((tE.add tC).const_mul B).const_add z)

open Clock.AppendixA
variable (P : MWZ.Window.Model)
def projectedSignal (k₁ k₂ k₃ k₄ ks : ℝ) (j : ℕ) (h : ℝ) : InIn.Reg :=
  let K := k₁+k₂
  let H := k₃+k₄
  fun e r => ↑(hardScale k₁ k₂ * hardScale k₃ k₄) * ordered
    (endpoint P true (-P.m)) (endpoint P true P.m)
    P.l P.m |Real.log (H/K)| (mixedPower P.m K H ks) j h e r

lemma bulk_coeff {v : ℝ} (ha : P.α ≠ 0) (hv : v^2 = P.m^2) :
    (endpoint P true v).coeff =
    (↑(-(P.α/P.Λ^2)):ℂ) * Clock.V (↑(1-P.c:ℝ)) (ix P.l) (Δ v)*J (P.l+v) := by
  rw [appendix P ha hv,AppendixA.end_match P.α P.c P.l P.m v ha (Action.mu_pos P.principal) hv]
  have t := line_coeff P.α (1-P.c) P.l P.m v ha hv
  rw [mul_assoc,← t]
  simp only [End.coeff,plainCoef,ofReal_neg,ofReal_div,ofReal_pow]
  ring

theorem four_signals (j : ℕ) (ha : P.α ≠ 0)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Ordered.EvaluatesOrdered (projectedSignal P k₁ k₂ k₃ k₄ ks j)
      (TeX.collapsedFinite P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks) := by
  have hm : 0 < P.m := Action.mu_pos P.principal
  have f := bulk_coeff P ha (neg_sq P.m)
  have g := bulk_coeff P ha (v := P.m) rfl
  rw [← sub_eq_add_neg] at f
  rw [← Paper.FiniteMatch.collapsed_eq]
  unfold projectedSignal
  apply with_order
  simp only [AppendixA.signal,← assemble,
    ← normalization P.α P.Λ P.m k₁ k₂ k₃ k₄ P.scale_pos hm h₁ h₂ h₃ h₄,
    mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs,ofReal_mul,mul_assoc]
  have t := (products _ _ P.l P.m |Real.log ((k₃+k₄)/(k₁+k₂))|
    (mixedPower P.m (k₁+k₂) (k₃+k₄) ks) _ _ hm (by simp [MWZ.Window.Split.endpoint,freq,sub_eq_add_neg]) rfl f g).scale
      (↑(hardScale k₁ k₂ * hardScale k₃ k₄):ℂ)
  rw [both_scales,mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs] at t
  rw [← hardScale_eq _ _ _ _ _ _ (add_pos h₁ h₂) (add_pos h₃ h₄)]
  simpa only [ofReal_mul,mul_assoc,mul_left_comm,mul_comm] using t
end MWZ.Ray
