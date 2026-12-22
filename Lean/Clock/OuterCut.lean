module
public import Clock.OuterCutFuture
public import Clock.OuterCutPast

/-! The inner time is restricted to a fixed interval. The outer time
ranges on both sides of it, so the ordered line continues as a free
solution before and after the source. The endpoint fluxes at the two
interior joins cancel exactly. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.OuterCut
open InIn

variable {z t k : ℂ}

/-- Evaluate the time ordering on the support of the inner vertex. -/
def clip (a b x : ℝ) := max a (min x b)

def ordered (a b : ℝ) (L : Kernel k z) (F : Wave) (x : ℝ) :=
  L.u x * left a L.A L.v F (clip a b x) + L.v x * right b L.B L.u F (clip a b x)

/-- Continue the two convolution coefficients at y as a free heavy mode. -/
def frozen (a b : ℝ) (L : Kernel k z) (F : Wave) (y : ℝ) : Sol k z 0 where
  f x := L.u x * left a L.A L.v F y + L.v x * right b L.B L.u F y
  v x := L.du x * left a L.A L.v F y + L.dv x * right b L.B L.u F y
  first x hx := ((L.hu.d x hx).mul_const _).add ((L.hv.d x hx).mul_const _)
  second x hx := by
    apply (((L.hu.dd x hx).mul_const (left a L.A L.v F y)).add
      ((L.hv.dd x hx).mul_const (right b L.B L.u F y))).congr_deriv
    simp only [Pi.zero_apply]
    ring
  cf := continuousOn_const

private lemma integrate (w : Window z t) (U : Leg) {F : Wave} (G : Sol U.k z F)
    (J : Wave) (e : EqOn J G.f (uIcc w.a w.b)) (hz : z ≠ 0) :
    IntervalIntegrable (lhs w.S U.v J) volume w.a w.b ∧
    (∫ x in w.a..w.b, lhs w.S U.v J x) =
      pinch z (w.mass (U.f*F)) - w.edge (flux z w.S U.f U.v G.f G.v)/(2*z) := by
  have ca : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun x hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  constructor
  · exact (((((ca.pow 3).mul w.cs).mul U.cv).mono w.neg).mul
      ((G.cont.mono w.neg).congr e)).intervalIntegrable
  · rw [← cut_eq w U G hz,cut,add_sub_cancel_right]
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [lhs,e hx]

private lemma flux_at {f g df dg : Wave} {x : ℝ} (h : f x = g x) (d : df x = dg x)
    (z : ℂ) (S K K' : Wave) :
    flux z S K K' f df x = flux z S K K' g dg x := by
  rw [flux,flux,h,d]

private lemma telescopic (P C a b c d : ℂ) :
    0 - (b-a)/C + (P - (c-b)/C) + (0 - (d-c)/C) = P + (a-d)/C := by ring

/-- A one-branch formula with the actual integrals over all three intervals. -/
theorem joined (w : Window z t) (U : Leg) (L : Kernel U.k z) {F : Wave}
    (hf : Bulk.Reg F) (hz : z ≠ 0) (hab : w.a ≤ w.b) {p q : ℝ}
    (hp : p ≤ w.a) (hq : w.b ≤ q) (hn : q < 0) :
    let J := ordered w.a w.b L F
    let R := frozen w.a w.b L F w.a
    let S := frozen w.a w.b L F w.b
    (∫ x in p..q, lhs w.S U.v J x) = pinch z (w.mass (U.f*F)) +
      (flux z w.S U.f U.v R.f R.v p - flux z w.S U.f U.v S.f S.v q)/(2*z) := by
  intro J R S
  let w₁ := {w with a := p, b := w.a, ha := hp.trans_lt w.ha, hb := w.ha}
  let w₂ := {w with a := w.b, b := q, ha := w.hb, hb := hn}
  let G := w.solve L F hf
  have j₁ : EqOn J R.f (uIcc p w.a) := by
    rw [uIcc_of_le hp]
    intro x hx
    simp only [J,R,ordered,clip,max_eq_left ((min_le_left x w.b).trans hx.2),frozen]
  have j₂ : EqOn J S.f (uIcc w.b q) := by
    rw [uIcc_of_le hq]
    intro x hx
    simp only [J,S,ordered,clip,min_eq_right hx.1,max_eq_right hab,frozen]
  have j : EqOn J G.f (uIcc w.a w.b) := by
    rw [uIcc_of_le hab]
    intro x hx
    simp only [J,G,ordered,clip,min_eq_left hx.2,max_eq_right hx.1,Window.solve,combine]
  obtain ⟨i₁,h₁⟩ := integrate w₁ U R J j₁ hz
  obtain ⟨i₂,h₂⟩ := integrate w₂ U S J j₂ hz
  obtain ⟨i,h⟩ := integrate w U G J j hz
  dsimp only [w₁,w₂] at h₁ i₁ h₂ i₂
  have g := intervalIntegral.integral_add_adjacent_intervals (i₁.trans i) i₂
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i,h₁,h,h₂] at g
  have z₀ (x : Window z t) : pinch z (x.mass (U.f*0)) = 0 := by simp [pinch,Window.mass]
  have v₁ : flux z w.S U.f U.v R.f R.v w.a = flux z w.S U.f U.v G.f G.v w.a :=
    flux_at (show R.f w.a = G.f w.a by rfl) (show R.v w.a = G.v w.a by rfl) _ _ _ _
  have v₂ : flux z w.S U.f U.v S.f S.v w.b = flux z w.S U.f U.v G.f G.v w.b :=
    flux_at (show S.f w.b = G.f w.b by rfl) (show S.v w.b = G.v w.b by rfl) _ _ _ _
  rw [← g,z₀,z₀]
  simp only [Window.edge,v₁,v₂]
  exact telescopic _ _ _ _ _ _

variable {r m : ℝ} (c : Cutoffs) (D : Kernel r (Δ m)) (F G : Wave)

/-- The two SK branches, including the integrals over the opposite
branch in `forward` and `backward`. T is positive and y is negative. -/
def raw (T y : ℝ) :=
  let w := c.window 0 m
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  (∫ x in -T..y, lhs w.S U.v (ordered c.a c.b (forward w D G) F) x) -
    (∫ x in -T..y, lhs w.S V.v (ordered c.a c.b (backward w D F) G) x)

def source (r m : ℝ) (F G : Wave) :=
  let w := c.window 0 m
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  pinch (Δ m) (w.mass (U.f*F) - w.mass (V.f*G))

def inner (u F : Wave) := ∫ t in c.a..c.b, density u F t

def lower (T : ℝ) := initial D
  (inner c D.u F - inner c D.u G) (inner c D.v F - inner c D.v G) T

def upper (y : ℝ) := boundary D (inner c D.v F) (-inner c D.u G) y

private lemma past_data (x : ℝ) :
    let w := c.window 0 m
    let R := frozen c.a c.b (forward w D G) F c.a
    let S := frozen c.a c.b (backward w D F) G c.a
    let A := inner c D.u F - inner c D.u G
    let B := inner c D.v F - inner c D.v G
    R.f x = D.v x*A ∧ R.v x = D.dv x*A ∧ S.f x = D.u x*B ∧ S.v x = D.du x*B := by
  simp only [frozen,forward,backward,Cutoffs.window,left,right,inner,
    intervalIntegral.integral_same,add_zero,zero_add,mul_zero]
  simp only [show density (fun x => -D.v x) G = fun t => -density D.v G t by
        ext t : 1; simp [density,neg_div],intervalIntegral.integral_neg]
  exact ⟨by ring,by ring,by ring,by ring⟩

private lemma future_data (x : ℝ) :
    let w := c.window 0 m
    let R := frozen c.a c.b (forward w D G) F c.b
    let S := frozen c.a c.b (backward w D F) G c.b
    let H := D.u x*inner c D.v F + D.v x*(-inner c D.u G)
    let K := D.du x*inner c D.v F + D.dv x*(-inner c D.u G)
    R.f x = H ∧ R.v x = K ∧ S.f x = H ∧ S.v x = K := by
  simp only [frozen,forward,backward,Cutoffs.window,left,right,inner,
    intervalIntegral.integral_same,add_zero,zero_add]
  exact ⟨trivial,trivial,by ring,by ring⟩

/-- Only the two true outer surfaces remain. -/
theorem finite (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G)
    {T y : ℝ} (ht : -c.a ≤ T) (hy : c.b ≤ y) (hn : y < 0) :
    raw c D F G T y = source c r m F G + (lower c D F G T - upper c D F G y)/(2*Δ m) := by
  let w := c.window 0 m
  let U := external r (-1) (by norm_num)
  let V := external r 1 (by norm_num)
  have hp : -T ≤ w.a := neg_le.mp ht
  have a := joined w U (forward w D G) hf (delta_ne m) hab hp hy hn
  have b := joined w V (backward w D F) hg (delta_ne m) hab hp hy hn
  obtain ⟨P,Q,R,S⟩ := past_data c D F G (-T)
  obtain ⟨H,K,M,N⟩ := future_data c D F G y
  simp only [raw]
  erw [a,b]
  simp only [source,pinch,lower,upper,initial,boundary,flux,w,U,V,Cutoffs.window] at P Q R S H K M N ⊢
  erw [P,Q,R,S,H,K,M,N]
  ring

end Clock.Bulk.SK.OuterCut
