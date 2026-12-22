module
public import Clock.Waveforms

/-! Shared real hard windows before the Abel average. The pair uses
the shifted source including the local insertion. The four-point sum
retains the surface terms of the neutral cuts and the integral of (e).
No endpoint limit is taken inside either input. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper
open InIn Bulk.SK

def pairBox (α c l m : ℝ) : Bulk.Cutoffs → ℂ :=
  if h : α ≠ 0 ∧ 0 < m then
    let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) (neg_ne_zero.mpr h.2.ne')
    PairFlux.hardVertex l V (↑(1-c:ℝ)) (conj (χ α l m)/α)
      (dictionary α l m (-m) h.1 (neg_sq _)).2.2.1
  else 0

def fourBox (α c l m r t u : ℝ) : Bulk.Cutoffs → Bulk.Four :=
  if h : α ≠ 0 ∧ 0 < r ∧ 0 < t ∧ 0 < u ∧ 0 < m then
    triangleJoint l m r t u h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (↑(1-c:ℝ)) (conj (χ α l m)/α) (dictionary α l m (-m) h.1 (neg_sq _)).2.2.1
  else 0

variable {α c l m r t u P : ℝ}

theorem pairBox_read (ha : α ≠ 0) (hm : 0 < m) :
    Reads (pairBox α c l m)
      (V (↑(1-c:ℝ)) (ix l) (Δ (-m)) * PairFlux.contact (l-m) (1/2)) := by
  rw [pairBox,dite_eq_left ⟨ha,hm⟩,sub_eq_add_neg]
  exact PairFlux.read_vertex _ _ (neg_ne_zero.mpr hm.ne') _ _ _

theorem fourBox_read (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    ReadsFour (fourBox α c l m r t u)
      (routed α c l m (-m) (Q (l-m) r t u) (abel (triangleLine l m r t u))) := by
  rw [fourBox,dite_eq_left ⟨ha,hr,ht,hu,hm⟩]
  have ne := neg_ne_zero.mpr hm.ne'
  exact read_triangle_of_edges hm hl hr ht hu hs ar at' au _ _ _
    (read_edge₂ l t u (BD.Schlafli.vacuum hr ne) ne (by linarith))
    (read_edge₂ l u r (BD.Schlafli.vacuum ht ne) ne (by linarith))
    (read_edge₂ l r t (BD.Schlafli.vacuum hu ne) ne (by linarith))

theorem sum_read {F : Bulk.Cutoffs → Bulk.Four} {v : Bulk.Four} (h : ReadsFour F v) :
    Reads (fun w => Bulk.sum (F w)) (Bulk.sum v) :=
  ((h.1.add h.2.1).add h.2.2.1).add h.2.2.2

/-- All four graphs are added on the same window, before a single
past average. The old iterated values agree at every positive mass. -/
theorem coherent_read (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Reads (fun w => Bulk.sum (fourBox α c l m r t u w))
      (Bulk.sum (readGraphs (hardGraphs α c l m r t u))) := by
  have f := fourBox_read (c := c) ha hm hl hr ht hu hs ar at' au
  have h := (physical_coefficients α c l m ha hm hl r t u hr ht hu hs ar at' au).2.2.1 1 one_pos
  simp only [one_mul,Bulk.SK.physical] at h
  rw [readGraphs,abel_eq h.1.2,abel_eq h.2.1.2,abel_eq h.2.2.1.2,abel_eq h.2.2.2.2]
  exact sum_read f

def phasePower (P l m : ℝ) : ℂ :=
  ↑(P^(-(3/2:ℝ))) * Complex.exp (-ix ((l-m)*Real.log P))

lemma soft_phase (hp : 0 < P) (l m : ℝ) :
    softAt (1/P) l (-m) (-1) = phasePower P l m := by
  rw [softAt_scale hp,phasePower,← cpow_ofNat,← cpow_sub _ _
    (ofReal_ne_zero.mpr hp.ne'),ofReal_cpow hp.le,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),← exp_add]
  congr 1
  unfold s ix
  push_cast
  rw [ofReal_log hp.le]
  ring

/-- S is the soft convolution on the common box. -/
def pairProduct (α c l m P : ℝ) (S : Reg) : Reg := fun e a =>
  S e a * softAt (1/P) l (-m) (-1) * I * observation (pairBox α c l m) e a

def fourProduct (α c l m r t u P : ℝ) (S : Reg) : Reg := fun e a =>
  S e a * softAt (1/P) l (-m) (-1) *
    observation (fun w => Bulk.sum (fourBox α c l m r t u w)) e a

theorem pairProduct_eval (ha : α ≠ 0) (hm : 0 < m) (hp : 0 < P)
    {S : Reg} (hS : Evaluates S (c * BD.g l m (-m))) :
    Evaluates (pairProduct α c l m P S) (phasePower P l m * BD.three (1-c) l m) := by
  have h := (hS.mul (pairBox_read (c := c) (l := l) ha hm).2).scale (phasePower P l m * I)
  have eq : PairFlux.contact (l-m) (1/2) = -2*Complex.sinh (angle (l-m))*J (l-m) := by
    norm_num [PairFlux.contact,show (1/2+1/2:ℝ)=1 by norm_num]
  rw [eq,show phasePower P l m * I *
        (c * BD.g l m (-m) * (V (↑(1-c:ℝ)) (ix l) (Δ (-m)) *
        (-2*Complex.sinh (angle (l-m))*J (l-m)))) = phasePower P l m * BD.three (1-c) l m by
      simp only [BD.three,Clock.sk,angle,ofReal_sub,ofReal_one,sub_sub_cancel];ring] at h
  apply h.congr
  intro e a _ _
  rw [pairProduct,soft_phase hp]
  ring

theorem fourProduct_eval (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) (hp : 0 < P)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) {n : ℝ} (hn : 0 < n)
    {S : Reg} (hS : Evaluates S (c * BD.g (n*l) (n*m) (-(n*m)))) :
    Evaluates (fourProduct α c (n*l) (n*m) r t u P S)
      (phasePower P (n*l) (n*m) * graphSum α c l m r t u n) := by
  have h := coherent_read (c := c) ha (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn)
    hr ht hu hs ar at' au
  apply ((hS.mul h.2).scale (phasePower P (n*l) (n*m))).congr
  intro e a _ _
  rw [fourProduct,soft_phase hp]
  ring

end Clock.Paper
