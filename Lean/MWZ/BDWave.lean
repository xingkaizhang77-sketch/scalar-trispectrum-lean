module
public import MWZ.BDCommon
/-! Assemble the four signed products with the actual projected original
hard amplitudes. Use the SK contact difference only as a nonzero unit. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

variable (P : MWZ.Window.Model) (p : MWZ.Window.Vec)

def rawUnit (l y : ℝ) (hn : y ≠ 0) :=
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  readValue (PairFlux.stripped l V.kernel PairFlux.direct)

/-- Normalize the three placements by the same unit-energy contact.
This is a representative of the integrated hard end, not an equality
of finite-time kernels. -/
def endIntegral (y : ℝ) (hn : y ≠ 0) : End :=
  let q := rawUnit P.l y hn
  let b := Raw.commonMixed P p y hn
  ⟨P.l+y,(b+b)/q,-(coupled P/P.Λ)⟩

lemma derivative_unit (y : ℝ) (hn : y ≠ 0) (hp : MWZ.Window.mag p = 1/2) :
    readValue (fromDirectSK P p y) =
      -(coupled P/P.Λ) * (InIn.factor (P.l+y) * rawUnit P.l y hn) := by
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  have j : rawUnit P.l y hn = PairFlux.contact (P.l+y) (1/2) :=
    abel_eq (PairFlux.read_direct P.l V).2
  rw [fromDirectSK_read P p y hn hp,actualDirect,readValue,abel_eq (read_direct V P.l).2,j]
  simp only [Bulk.current,move,InIn.factor,Δ,ix,ofReal_add]
  ring_nf
  simp only [I_sq]
  ring

lemma as_ratio (y : ℝ) (hn : y ≠ 0) (hp : MWZ.Window.mag p = 1/2) :
    (endIntegral P p y hn).coeff =
    (readValue (fromDirectSK P p y) + (Raw.commonMixed P p y hn + Raw.commonMixed P p y hn)) /
      (rawUnit P.l y hn) * J (P.l+y) := by
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  have j : rawUnit P.l y hn = PairFlux.contact (P.l+y) (1/2) :=
    abel_eq (PairFlux.read_direct P.l V).2
  have ne := AppendixA.contact_ne (P.l+y)
  rw [derivative_unit P p y hn hp]
  simp only [End.coeff,endIntegral,j]
  field_simp
  ring

theorem end_coeff (y : ℝ) (hn : y ≠ 0) (hp : MWZ.Window.mag p = 1/2)
    (ha : P.α ≠ 0) (hl : P.l ≠ 0) (hm : 0 < P.m) (hy : y^2=P.m^2) :
    (endIntegral P p y hn).coeff =
      (↑(-(P.α/P.Λ^2)):ℂ) * Clock.V (↑(1-P.c:ℝ)) (ix P.l) (Δ y)*J (P.l+y) := by
  let H := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  have j : rawUnit P.l y hn = PairFlux.contact (P.l+y) (1/2) :=
    abel_eq (PairFlux.read_direct P.l H).2
  have ne := AppendixA.contact_ne (P.l+y)
  simp only [as_ratio P p y hn hp,Raw.agree P p hp y hn,Raw.all_hard P p y hp hn ha hl hm hy,
    rotRead_eq P y ha hm hy,j,ofReal_neg,ofReal_div,ofReal_pow]
  field_simp

/-- Each hard end carries two free legs, a measure of degree three and a
heavy-field power of degree minus three halves. The coupling is already
present in the two action integrals. -/
def hardScale (x y : ℝ) :=
  (extNorm x).re * (extNorm y).re * ((x+y)^3 / (x+y)^((3:ℝ)/2))

lemma hardScale_eq (α Λ x y u v : ℝ) (h : 0 < x+y) (g : 0 < u+v) :
    hardScale x y * hardScale u v * (-(α/Λ^2))^2 = AppendixA.legs α Λ x y u v := by
  have f {a : ℝ} (ha : 0 < a) : a^3 / a^((3:ℝ)/2) = a^((3:ℝ)/2) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos ha _).ne',← Real.rpow_add ha]
    norm_num
  rw [hardScale,hardScale,f h,f g,AppendixA.legs,Real.mul_rpow h.le g.le]
  ring

lemma both_scales (l m L d : ℝ) (X A B : ℂ) :
    clockSum l m L X (d*A) (d*B) = d^2 * clockSum l m L X A B := by
  have h (x : ℂ) : normSq ((d:ℂ)*x) = d^2 * normSq x := by
    rw [normSq_mul,normSq_ofReal,pow_two]
  have e (Y : ℂ) : (d:ℂ)*B*conj ((d:ℂ)*A)*Y = (↑(d^2:ℝ):ℂ)*(B*conj A*Y) := by
    rw [map_mul,conj_ofReal,ofReal_pow]
    ring
  simp only [clockSum,Clock.summed,mul_assoc (d:ℂ) A,mul_assoc (d:ℂ) B (J _),h,e,
    re_ofReal_mul,im_ofReal_mul]
  ring

def signalIntegral (k₁ k₂ k₃ k₄ ks : ℝ) : InIn.Reg :=
  if h : P.m ≠ 0 then
    let K := k₁+k₂
    let H := k₃+k₄
    fun e r => ↑(hardScale k₁ k₂ * hardScale k₃ k₄) * BD.exchangeEnds
      (endIntegral P p (-P.m) (neg_ne_zero.mpr h)) (endIntegral P p P.m h)
      P.l P.m |Real.log (H/K)| (AppendixA.mixedPower P.m K H ks) e r
  else fun _ _ => 0

open Clock.BD
lemma products (p q : End) (l m L : ℝ) (X A B : ℂ) (hm : 0 < m)
    (hp : p.w=l-m) (hq : q.w=l+m)
    (a : p.coeff = A * J (l-m)) (b : q.coeff = B * J (l+m)) :
    Evaluates (exchangeEnds p q l m L X)
      ((thermal m:ℂ)*↑(clockSum l m L X A B)) := by
  have h := project_eval l m L ((2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))*X) p q hp hq
  rw [a,b] at h
  have k : Evaluates (InIn.projected l m L ((2:ℂ)^(-2*ix m)*(Gamma (-ix m)/Gamma (ix m))*X) p q)
      (↑(clockSum l m L X A B):ℂ) := by
    convert h using 2
    unfold clockSum Clock.cross
    simp only [map_mul]
    congr 1
    ring
  apply (k.scale (thermal m)).congr
  intro ε r hr hs
  have scale (p q : End) (k a b : ℝ) :
      channel p q (k*a) (k*b) ε r = k*channel p q a b ε r := by
    unfold channel
    push_cast
    ring
  have lo (p : End) : channel p p (thermal m) (decay m^2*thermal m) ε r =
      thermal m*channel p p 1 (decay m^2) ε r := by
    simpa [mul_comm (decay m^2) (thermal m)] using scale p p (thermal m) 1 (decay m^2)
  have hi (p : End) : channel p p (decay m^2*thermal m) (thermal m) ε r =
      thermal m*channel p p (decay m^2) 1 ε r := by
    simpa [mul_comm (decay m^2) (thermal m)] using scale p p (thermal m) (decay m^2) 1
  have cross (p q : End) : channel p q (decay m) (decay m) ε r =
      decay m*channel p q 1 1 ε r := by simpa using scale p q (decay m) 1 1
  simp only [exchangeEnds,InIn.projected,inin_eq _ _ _ _ _ _ _ hr hs,late_low,late_norm m hm,
    coherence m hm,relativePhase,lo,hi,cross,ofReal_mul,map_add,map_mul,conj_ofReal]
  ring


open Clock.AppendixA
theorem finite_four (hp : MWZ.Window.mag p = 1/2)
    (ha : P.α ≠ 0) (hl : P.l ≠ 0)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Evaluates (signalIntegral P p k₁ k₂ k₃ k₄ ks)
      (↑(AppendixA.signal P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks) : ℂ) := by
  have hm : 0 < P.m := Action.mu_pos P.principal
  have a := end_coeff P p (-P.m) (neg_ne_zero.mpr hm.ne') hp ha hl hm (neg_sq _)
  have b := end_coeff P p P.m hm.ne' hp ha hl hm rfl
  rw [← sub_eq_add_neg] at a
  simp only [signalIntegral,dite_eq_left hm.ne',AppendixA.signal,← assemble,
    ← normalization P.α P.Λ P.m k₁ k₂ k₃ k₄ P.scale_pos hm h₁ h₂ h₃ h₄,
    mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs,ofReal_mul,mul_assoc]
  have t := (products _ _ P.l P.m |Real.log ((k₃+k₄)/(k₁+k₂))|
    (mixedPower P.m (k₁+k₂) (k₃+k₄) ks) _ _ hm (by simp [endIntegral,sub_eq_add_neg]) rfl a b).scale
      (↑(hardScale k₁ k₂ * hardScale k₃ k₄):ℂ)
  rw [both_scales,mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs] at t
  rw [← hardScale_eq _ _ _ _ _ _ (add_pos h₁ h₂) (add_pos h₃ h₄)]
  simpa only [ofReal_mul,mul_assoc,mul_left_comm,mul_comm] using t

/-- Use a physical family, keeping the background solution and the mass relation
at each scale. The function compared with the paper is the value of the integrals. -/
theorem leading_four (hp : MWZ.Window.mag p = 1/2)
    (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l)
    (family : ℝ → MWZ.Window.Model)
    (h : ∀ n, 0 < n → (family n).α = α ∧ (family n).Λ = Λ ∧ (family n).c = c ∧
      (family n).l = n*l ∧ (family n).m = n*m)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Tendsto (fun n : ℝ => n*((abel (signalIntegral (family n) p k₁ k₂ k₃ k₄ ks)).re -
      TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄))) atTop (𝓝 0) := by
  apply (AppendixA.leading α Λ c l m k₁ k₂ k₃ k₄ ks hΛ hm hl h₁ h₂ h₃ h₄ hs).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨e,f,j,k,z⟩ := h n hn
  have a := finite_four (family n) p hp (by rw [e]; exact ha)
    (by rw [k]; exact (mul_pos hn (hm.trans hl)).ne') h₁ h₂ h₃ h₄ hs
  rw [abel_eq a,ofReal_re,e,f,j,k,z]
end MWZ.Original.Bridge
