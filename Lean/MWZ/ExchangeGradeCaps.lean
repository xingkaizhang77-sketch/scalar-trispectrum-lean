module
public import MWZ.ExchangeGradeNode

/-! A single constant controls each angular vertex for every lower
surface and every −1 ≤ b < 0. The order of the polynomial weight
is arbitrary and introduces no inverse powers of the late cutoff. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGrade
open MWZ.LogPlane MWZ.Window MWZ.Sector
open MWZ.Pure (Allowed budget diag)

def Tight (M : ℕ) (θ : ℝ) (a : Bool) (F : SourceFn) (H : ℝ → ℝ → ℝ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ w : Cutoffs, -1≤w.b → ∀ t≤w.b,
    (1+|t|)^M * ‖node (ray w θ) a F t‖ * H w.b t ≤ C

variable (M : ℕ) {θ A σ : ℝ} (h : Allowed θ θ) (hA : 0≤A)
    (p : Model) (a q : Bool) {i : Vec}

lemma tight {g d : ℝ} {F : SourceFn} {H : ℝ → ℝ → ℝ}
    (hf : Grade (Pure.vertex θ θ a F) g)
    (hl : Grade (fun w t => (H w.b t:ℂ)) d) (hd : g+d<0) :
    Tight M θ a F H := by
  obtain ⟨C,nC,z⟩ := (((polynomial M).prefix hf).mul hl).close hd
  refine ⟨C,nC,fun w hw t ht => ?_⟩
  let u : Cutoffs := ⟨t,w.b,ht.trans_lt w.hb,w.hb⟩
  have v := z u hw t ⟨le_rfl,ht⟩
  rw [norm_mul,norm_mul,norm_pow,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1+|t|),Pure.vertex,diag] at v
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (show 0≤(1+|t|)^M * ‖node (ray w θ) a F t‖ by positivity)).trans v

include h hA
lemma cap_pair (hi : 0<mag i) (x : Option Bool) (hs : 3*σ<mag i) :
    Tight M θ a (LogPlane.pair p a 0 q i i x) (fun b => budget b θ A σ) := by
  apply tight M a (pairG h a p q le_rfl hi hi x) (chargeGrade θ σ hA)
  unfold Pure.energy
  linarith [mul_lt_mul_of_pos_right hs h.pos,mul_pos hi h.pos]

lemma cap_mid (hi : 0<mag i) (hs : 3*σ<mag i) :
    Tight M θ a (LogPlane.center p a 0 i)
      (fun b z => budget b θ A σ z * budget b θ A (mag i) z) := by
  have j := (chargeGrade θ σ hA).mul (chargeGrade θ (mag i) hA)
  simp only [← ofReal_mul] at j
  apply tight M a (centerG h a p le_rfl hi) j
  unfold Pure.energy
  linarith [mul_lt_mul_of_pos_right hs h.pos]

lemma cap_last (hi : 0<mag i) (y : Bool) :
    Tight M θ a (LogPlane.mix p a 0 q i y) (fun b => budget b θ A (mag i)) := by
  apply tight M a (mixG h a p q le_rfl hi y) (chargeGrade θ (mag i) hA)
  unfold Pure.energy
  linarith [mul_pos hi h.pos]

end MWZ.ExchangeGrade
