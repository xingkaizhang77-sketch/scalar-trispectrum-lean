module
public import MWZ.SharedWave
public import Clock.AppendixB

/-! Both signed powers of the projected single-soft tree at finite
parameters. The contact diagram uses the Wick expansion of the two
vertices. The other primitive keeps the three measured Dyson routings.
Only the late power varies between the branches. The soft time integral
and the background use the same positive mass. -/
open Complex Clock Clock.InIn Clock.Paper Filter QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ

/-- In the projected sector the hard end is later. The soft contour sum
can be evaluated on either hard branch and pulled outside the hard tree. -/
def softContour (α c l m j P e a : ℝ) (b : Bool) :=
  ∑ s : Bool, phase s * (I * softVertex α c l m P e a (phase s)) *
    propagator true b s (BD.late (-j)) (conj (BD.late j))

lemma softContour_eq (α c l m j P e a : ℝ) (b : Bool) :
    softContour α c l m j P e a b = BD.bothLower α (1-c) l m (-j) e (a/P) (a⁻¹/P) := by
  cases b <;> simp [softContour,QFT.InIn.phase,propagator,softVertex,BD.bothLower] <;>
    ring_nf <;> simp [I_sq] <;> ring

def finiteSingleBranch (α c l m j r t u P : ℝ) : Reg := fun e a =>
  let D := softGraph .single
    (fun b => I * triangleTime P l j r t u (phase b) e a /
      (((P:ℂ)*r)*(P*t:ℂ)*(P*u))) (softVertex α c l m P e a) j
  let H := softContour α c l m j P e a true * Dyson.measuredAt l j r t u P e a
  Bulk.sum (Paper.routed α c l m (-j) D H)

def finiteSingle (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : Reg :=
  let K := k₁+k₂+k₃
  let f := fun j => finiteSingleBranch α c l m j (k₁/K) (k₂/K) (k₃/K) (K/k₄)
  orientations (singleNorm α Λ k₁ k₂ k₃ k₄) fun e a => f m e a + f (-m) e a

lemma finiteSingleBranch_pos (α c l m r t u P : ℝ) :
    finiteSingleBranch α c l m m r t u P = sharedSingle α c l m r t u P := by
  funext e a
  simp only [finiteSingleBranch,sharedSingle,softContour_eq,softBox]

private lemma contact_tree (α c l m j r t u P e a : ℝ) :
    softGraph .single (fun b => I * triangleTime P l j r t u (phase b) e a /
      (((P:ℂ)*r)*(P*t:ℂ)*(P*u))) (softVertex α c l m P e a) j =
    BD.bothLower α (1-c) l m (-j) e (a/P) (a⁻¹/P) * quarticTime P l j r t u e a := by
  simp only [softGraph_eq,softVertex,BD.bothLower,quarticTime,
    QFT.InIn.phase,ite_true,Bool.false_eq_true,ite_false,neg_neg]
  rw [show ∀ p q w : ℂ, I * (I*p/w - I*q/w) = (q-p)/w from by
    intro p q w; ring_nf; simp [I_sq]]
  ring

private lemma response_eval (α c l m j : ℝ) {F G : Reg} {x y : ℂ}
    (hf : Evaluates F x) (hg : Evaluates G y) :
    Evaluates (fun e a => Bulk.sum (Paper.routed α c l m (-j) (F e a) (G e a)))
      (Bulk.sum (Paper.routed α c l m (-j) x y)) := by
  obtain ⟨f,hf,hx⟩ := hf
  obtain ⟨g,hg,hy⟩ := hg
  have u : Continuous (fun z : ℂ × ℂ => Bulk.sum (Paper.routed α c l m (-j) z.1 z.2)) := by
    simp only [Paper.routed,Bulk.sum,Bulk.route,Bulk.charged,Bulk.source,Bulk.pinch,Bulk.current,
      Bulk.split,Bulk.move]
    fun_prop
  exact ⟨fun e => Bulk.sum (Paper.routed α c l m (-j) (f e) (g e)),
    fun e he => (u.tendsto _).comp ((hf e he).prodMk_nhds (hg e he)),
    (u.tendsto _).comp (hx.prodMk_nhds hy)⟩

private lemma route_scale (α c l m j : ℝ) (v q H : ℂ) :
    Bulk.sum (Paper.routed α c l m (-j) (v*q) (v*H)) = v * Bulk.sum (Paper.routed α c l m (-j) q H) := by
  simp only [Paper.routed,Bulk.sum,Bulk.route,Bulk.charged,Bulk.source,Bulk.pinch,Bulk.current,
    Bulk.split,Bulk.move]
  ring

variable {α Λ c l m j r t u P k₁ k₂ k₃ k₄ : ℝ}

/-- Remove the two common regulators before taking any large-parameter
limit. The target retains the phase of each complex orientation. -/
theorem finiteSingleBranch_eval (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m) (hj : j ≠ 0)
    (hy : (-j)^2=m^2) (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (finiteSingleBranch α c l m j r t u P)
      (phasePower P l j * AppendixB.coef c l m j r t u) := by
  have S := AppendixC.soft_eval (c := c) (y := -j) ha hl hm hp
  have D := quarticTime_eval hp hr ht hu hs l j
  have H := Dyson.measuredAt_eval hp hr ht hu hj
    (Bulk.SK.triangleLine_finite (l := l) hj hr ht hu hs ar at' au)
  rw [soft_phase hp] at H
  have v := response_eval α c l m j (S.mul D) (S.mul H)
  obtain ⟨hz,ht',hh,_⟩ := dictionary α l m (-j) ha hy
  rw [mul_left_comm _ (phasePower ..),mul_left_comm _ (phasePower ..),route_scale,
    diagrams_match α c _ _ _ ha hy,soft_exact _ _ _ _ hz ht' hh] at v
  apply v.congr
  intro e a _ _
  rw [finiteSingleBranch,contact_tree,softContour_eq]

theorem finiteSingle_eval (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    Evaluates (finiteSingle α Λ c l m k₁ k₂ k₃ k₄) (AppendixB.signal α Λ c l m k₁ k₂ k₃ k₄) := by
  obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
  have hp : 0 < (k₁+k₂+k₃)/k₄ := by positivity
  have h := (finiteSingleBranch_eval (c := c) ha hl hm hm.ne' (neg_sq _) hp hr ht hu hs ar at' au).add
    (finiteSingleBranch_eval ha hl hm (neg_ne_zero.mpr hm.ne') (by rw [neg_neg]) hp hr ht hu hs ar at' au
      (c := c))
  convert (h.add h.bar).scale ((singleNorm α Λ k₁ k₂ k₃ k₄:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,AppendixC.wave_re,AppendixC.wave_re,sub_neg_eq_add,
    single_norm _ _ _ _ _ _ hΛ h₁ h₂ h₃ h₄]
  simp only [AppendixB.signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring

end MWZ
