module
public import MWZ.Waveforms
public import Clock.SharedWave

/-! Branch sums with physical external legs, a finite soft mixing
integral and the three Dyson routings still inside the common window. -/
open Complex Clock Clock.InIn Clock.Paper Filter QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ

def softVertex (α c l m P e a : ℝ) (j : ℂ) :=
  BD.branchLower l m j e (a/P) (a⁻¹/P) +
  BD.dotBranchWindow α (1-c) l m j e (a/P) (a⁻¹/P)

def sharedThree (α c l m P : ℝ) : Reg := fun e a =>
  softGraph .squeezed
    (fun b => -pairTime P l m (Paper.hard α c l m (-m)) (phase b) e a)
    (softVertex α c l m P e a) m / (P:ℂ)^3

def sharedSingle (α c l m r t u P : ℝ) : Reg := fun e a =>
  let D := softGraph .single
    (fun b => I * triangleTime P l m r t u (phase b) e a /
      (((P:ℂ)*r)*(P*t:ℂ)*(P*u))) (softVertex α c l m P e a) m
  Bulk.sum (Paper.routed α c l m (-m) D
    (softBox α c l m P e a * Dyson.measuredAt l m r t u P e a))

lemma sharedThree_eq (α c l m P : ℝ) :
    sharedThree α c l m P = pairTimeProduct α c l m P (softBox α c l m P) := by
  funext e a
  simp only [sharedThree,softGraph_eq,softVertex,softBox,BD.bothLower,
    pairTimeProduct,QFT.InIn.phase,ite_true,Bool.false_eq_true,ite_false,neg_neg]
  ring

lemma sharedSingle_eq {l m r t u P e a : ℝ} (α c : ℝ)
    (hp : 0 < P) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hm : 0 < m)
    (he : 0 < e) (ha : 0 < a) (hs : a < 1) :
    sharedSingle α c l m r t u P e a =
      fourTimeProduct α c l m r t u P (softBox α c l m P) e a := by
  rw [sharedSingle,fourTimeProduct,Dyson.measuredAt_eq hp hr ht hu hm.ne' he ha hs]
  apply congrArg (fun z => Bulk.sum (Paper.routed α c l m (-m) z _))
  simp only [softGraph_eq,softVertex,softBox,BD.bothLower,quarticTime,
    QFT.InIn.phase,ite_true,Bool.false_eq_true,ite_false,neg_neg]
  rw [show ∀ p q w : ℂ, I * (I*p/w - I*q/w) = (q-p)/w from by
    intro p q w; ring_nf; simp [I_sq]]
  ring

theorem shared_waveforms (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l) :
    Waveforms α Λ c l m (fourAt α c) (sharedThree α c) (sharedSingle α c) := by
  have e : fourAt α c = Paper.collapsedWave α c := by
    funext l m R j h
    exact fourAt_eq α c l m R j h
  rw [e]
  apply from_windows ha hΛ hm hl
  · intro P n hp hn
    rw [sharedThree_eq]
    exact (pair_agreement ha (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn) hp).2
  intro r t u P n hp hr ht hu hs ar at' au hn
  obtain ⟨L,v,g⟩ := (four_agreement (c := c) ha hm hl hp hr ht hu hs ar at' au hn).2
  refine ⟨L,fun e he => (v e he).congr' ?_,g⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha' h1 using (sharedSingle_eq α c hp hr ht hu (mul_pos hn hm) he ha' h1).symm

end MWZ
