module
public import Clock.TimeWave
public import Clock.SharedHard

/-! Shared regulators for the projected external signals. The same e
and a enter the soft convolution, the hard contact and the three mixed
routings. No regulated factor is replaced by its limit inside the kernel. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn Bulk.SK

def pairTimeProduct (α c l m P : ℝ) (S : Reg) : Reg := fun e a =>
  let p := hard α c l m (-m)
  S e a * (-I) * (pairTime P l m p I e a - pairTime P l m p (-I) e a) / (P:ℂ)^3

def fourTimeProduct (α c l m r t u P : ℝ) (S : Reg) : Reg := fun e a =>
  Bulk.sum (routed α c l m (-m) (S e a * quarticTime P l m r t u e a)
    (S e a * triangleAtLine l m r t u P e a))

variable {α c l m r t u P : ℝ}

lemma pair_raw {j : ℝ} (ha : α ≠ 0) (hy : (-j)^2=m^2) :
    let p := hard α c l m (-j)
    Evaluates (fun e a => -I*(p.raw I e a - p.raw (-I) e a))
      (V (↑(1-c:ℝ)) (ix l) (Δ (-j)) * (Clock.sk (l-j)*J (l-j))) := by
  intro p
  have h := ((p.evaluate I (.inl rfl)).add ((p.evaluate (-I) (.inr rfl)).scale (-1))).scale (-I)
  have hw : p.w = l-j := by simp only [p,hard,sub_eq_add_neg]
  have hc : p.coeff = V (↑(1-c:ℝ)) (ix l) (Δ (-j))*J (l-j) := by
    rw [show p = line α (1-c) l m (-j) from hard_match _ _ _ _ _,line_coeff _ _ _ _ _ ha hy,
      ← sub_eq_add_neg]
  simp only [plusAns,minusAns,hw,hc,neg_one_mul,← sub_eq_add_neg] at h
  convert h using 1
  unfold Clock.sk angle Complex.sinh
  ring

theorem pairTimeProduct_eval (ha : α ≠ 0) (_hm : 0 < m) (hp : 0 < P)
    {S : Reg} (hS : Evaluates S (c * BD.g l m (-m))) :
    Evaluates (pairTimeProduct α c l m P S) (phasePower P l m * BD.three (1-c) l m) := by
  have h := (hS.mul (pair_raw (l := l) (m := m) (c := c) ha (neg_sq _))).scale (phasePower P l m)
  have g : (c:ℂ)*BD.g l m (-m) * (V (↑(1-c:ℝ)) (ix l) (Δ (-m)) * (Clock.sk (l-m)*J (l-m))) =
      BD.three (1-c) l m := by
    simp only [BD.three,ofReal_sub,ofReal_one,sub_sub_cancel,mul_assoc]
  rw [g] at h
  apply h.congr
  intro e a ha' hs
  let p := hard α c l m (-m)
  have hw : p.w = l-m := by simp only [p,hard,sub_eq_add_neg]
  rw [pairTimeProduct,← soft_phase hp,softAt_scale hp]
  dsimp only [p] at hw ⊢
  simp only [pairTime_eq P l m _ I I_sq,pairTime_eq P l m _ (-I) (by rw [neg_sq,I_sq]),
    pairAt_scale hp ha' hs l m _ _ _ hw,hw]
  ring

private lemma combine_two {F G : Reg} {x y : ℂ}
    (hf : Evaluates F x) (hg : Evaluates G y) (op : ℂ → ℂ → ℂ)
    (hc : Continuous (fun z : ℂ × ℂ => op z.1 z.2)) :
    Evaluates (fun e a => op (F e a) (G e a)) (op x y) := by
  obtain ⟨f,hf,hx⟩ := hf
  obtain ⟨g,hg,hy⟩ := hg
  exact ⟨fun e => op (f e) (g e),fun e he =>
    (hc.tendsto _).comp ((hf e he).prodMk_nhds (hg e he)),
    (hc.tendsto _).comp (hx.prodMk_nhds hy)⟩

lemma quarticTime_eval (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (l m : ℝ) :
    Evaluates (quarticTime P l m r t u) (phasePower P l m * Q (l-m) r t u) := by
  have hs' : (r:ℂ)+t+u=1 := by exact_mod_cast hs
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have ht' := ofReal_ne_zero.mpr ht.ne'
  have hu' := ofReal_ne_zero.mpr hu.ne'
  have h := (InIn.cubic (l-m) r t u hs' hr' ht' hu').map
    (fun z => z/((r:ℂ)*t*u)) (by fun_prop)
  rw [mul_div_cancel_left₀ _ (by simp [hr',ht',hu'] : (r:ℂ)*t*u ≠ 0)] at h
  apply (h.scale (phasePower P l m)).congr
  intro e a ha hlt
  rw [quarticTime_eq _ _ _ _ _ _ hs',quarticAt_scale hp ha hlt,← soft_phase hp,softAt_scale hp]
  rfl

private lemma route_linear (α c l m : ℝ) (v q H : ℂ) :
    Bulk.sum (routed α c l m (-m) (v*q) (v*H)) = v * Bulk.sum (routed α c l m (-m) q H) := by
  simp only [routed,Bulk.sum,Bulk.route,Bulk.charged,Bulk.source,Bulk.pinch,Bulk.current,
    Bulk.split,Bulk.move]
  ring

theorem fourTimeProduct_eval (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) (hp : 0 < P)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) {n : ℝ} (hn : 0 < n)
    {S : Reg} (hS : Evaluates S (c * BD.g (n*l) (n*m) (-(n*m)))) :
    Evaluates (fourTimeProduct α c (n*l) (n*m) r t u P S)
      (phasePower P (n*l) (n*m) * graphSum α c l m r t u n) := by
  obtain ⟨ev,_,G,_⟩ := physical_coefficients α c l m ha hm hl r t u hr ht hu hs ar at' au
  have A := quarticTime_eval hp hr ht hu hs (n*l) (n*m)
  have H := triangleAtLine_eval hp (ev n hn)
  rw [soft_phase hp] at H
  have K := combine_two A H (fun q v => Bulk.sum (routed α c (n*l) (n*m) (-(n*m)) q v))
    (by
      simp only [routed,Bulk.sum,Bulk.route,Bulk.charged,Bulk.source,Bulk.pinch,Bulk.current,
        Bulk.split,Bulk.move]
      fun_prop)
  have g := G n hn
  rw [graphSum,readGraphs,abel_eq g.1.2,abel_eq g.2.1.2,abel_eq g.2.2.1.2,abel_eq g.2.2.2.2]
  rw [route_linear] at K
  rw [mul_left_comm]
  apply (hS.mul K).congr
  intro e a _ _
  rw [fourTimeProduct,route_linear]

end Clock.Paper
