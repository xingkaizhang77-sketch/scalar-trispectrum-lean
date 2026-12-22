module
public import MWZ.JoinTotal
/-! Common real switch on all vertices plus an optional switch on the harder pair. Both factors are independent of SK signs. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

variable {n u v : ℕ}
def first (e δ : ℝ) (f : Bool) := if f then e + δ else e
def last (e δ : ℝ) (f : Bool) := if f then e else e + δ

def extra (δ : ℝ) (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) (t : Times n) :=
  if f then Tilt.switch δ (t ∘ fst σ) else Tilt.switch δ (t ∘ snd σ)
def side (δ : ℝ) (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) (G : Weight n) : Weight n :=
  fun a t => extra δ σ f t * G a t

lemma off (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) (G : Weight n) :
    side 0 σ f G = G := by
  funext a t
  cases f <;> simp [side,extra,Tilt.switch]

lemma separate (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) (t : Times n) :
    Tilt.switch e t * extra δ σ f t =
      Tilt.switch (first e δ f) (t ∘ fst σ) * Tilt.switch (last e δ f) (t ∘ snd σ) := by
  rw [Switch.separate_weight e σ]
  cases f <;> simp only [first,last,extra,Bool.false_eq_true,ite_true,ite_false,Tilt.switch,
    add_mul,neg_add,Real.exp_add,ofReal_mul] <;> ring

lemma reg (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) {G : Weight n} (c : Late.Regular G) :
    Late.Regular (side δ σ f G) := by
  have a : Continuous (extra δ σ f) := by
    unfold extra;cases f <;> simp only [ite_true,ite_false,Bool.false_eq_true,Tilt.switch,Tilt.length,
      Function.comp_apply] <;> fun_prop
  exact fun W b => a.continuousOn.mul (c W b)

lemma smaller (hδ : 0 ≤ δ) (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool)
    {G : Weight n} {m C L : ℝ} {i j : Fin n} (c : Major L m s C G i j) :
    Major L m s C (side δ σ f G) i j := by
  intro t ht
  have a {k : ℕ} (y : Times k) : ‖Tilt.switch δ y‖ ≤ 1 := by
    rw [Tilt.switch,norm_real,Real.norm_of_nonneg (by positivity)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ
      ((norm_nonneg _).trans (Tilt.above y))))
  have b : ‖extra δ σ f t‖ ≤ 1 := by unfold extra;split <;> exact a _
  have r : Late.delta m s (side δ σ f G) i j t = extra δ σ f t * Late.delta m s G i j t := by
    simp only [Late.delta,side,mul_assoc,Finset.mul_sum]
  rw [r,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (c t ht)

end MWZ.Sample
