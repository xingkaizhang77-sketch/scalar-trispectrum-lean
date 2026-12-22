module
public import MWZ.BDPast
/-! Keep the factor L in the Abel weight. The two, three and four vertex
measures respectively give (4/L³)², (4/L³)³ and (4/L³)⁴. The product
with L is bounded by an explicit polynomial, even at the lower endpoint. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk QFT.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {p : Model} {k : Mom} {L d D s : ℝ}

def Moments (g : ℝ → ℝ) := ∀ n : ℕ, IntegrableOn (fun t => t^n*g t) (Ioi 0)
def Growth (f : ℝ → ℝ) := ∀ g, Moments g → Moments (fun t => f t*g t)
variable {f g : ℝ → ℝ}
lemma Growth.const (c : ℝ) : Growth (fun _ => c) := by
  intro g h n
  simp only [mul_left_comm _ c]
  exact (h n).const_mul _
lemma Growth.var : Growth (fun t => t) := by
  intro g h n
  simpa only [pow_succ,mul_assoc] using h (n+1)
lemma Growth.add (a : Growth f) (b : Growth g) : Growth (fun t => f t+g t) := by
  intro k h n
  simp only [add_mul,mul_add]
  exact (a k h n).add (b k h n)
lemma Growth.mul (a : Growth f) (b : Growth g) : Growth (fun t => f t*g t) := by
  intro k h
  simp only [mul_assoc]
  exact a _ (b k h)
lemma Growth.pow (n : ℕ) (a : Growth f) : Growth (fun t => f t^n) := by
  induction n with
  | zero => simp only [pow_zero];exact Growth.const _
  | succ n ih => simp only [pow_succ];exact ih.mul a
lemma Growth.finite (a : Growth f) {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun L => f L * Real.exp (-e*L)) (Ioi 0) := by
  have h : Moments (fun t => Real.exp (-e*t)) := by
    intro n
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < (n:ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) n)]) one_pos he
  simpa only [pow_zero,one_mul] using a _ h 0

namespace Profile
variable (R : Profile p)
def arm (d D L : ℝ) :=
  let C := legCost d D R.a R.b L
  4*‖-2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ)‖*C*costM p L C*R.v^2
def poly (d D L : ℝ) :=
  let a := R.leftCost d D L
  let b := R.arm d D L
  98*(16*a^2*R.e*R.v*4^2 + (8*a*b*R.e*R.v*4^3*L + 4*b^2*R.e*R.v*4^4*L^2))
lemma grows (d D : ℝ) : Growth (R.poly d D) := by
  have leg : Growth (legCost d D R.a R.b) := by
    unfold legCost
    repeat' first | exact Growth.const _ | exact Growth.var | apply Growth.add | apply Growth.mul
  have a : Growth (R.leftCost d D) := by
    unfold leftCost costA
    repeat' first | exact leg | exact Growth.const _ | exact Growth.var | apply Growth.add | apply Growth.mul
  have b : Growth (R.arm d D) := by
    unfold arm costM
    dsimp only
    repeat' first | exact leg | exact Growth.const _ | exact Growth.var | apply Growth.add | apply Growth.mul
  unfold poly
  dsimp only
  repeat' first | exact a | exact b | exact Growth.const _ | exact Growth.var | apply Growth.add | apply Growth.mul

lemma area (l : 0 < L) (d D : ℝ) :
    L*(98*(normCost L (R.aCost d D L) 2 +
      (normCost L (R.bCost d D L) 3 + normCost L (R.cCost d D L) 4))) = R.poly d D L := by
  have e : R.armCost d D L = L^4*R.arm d D L := by
    simp only [armCost,arm,costV]
    ring
  simp only [volumeCost l,aCost,bCost,cCost,poly,softCost,e]
  field_simp

lemma bound (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) (ps : 0 < s) (j : HardBand d D k)
    (mom : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    EstimateAll l s (R.poly d D L/L) (residual p k s) := by
  have a := sum_entries (R.all_classes g pot hg l hd hD ps) j mom eq collapsed (by rfl)
  rw [sizes.1] at a
  obtain ⟨u,v,w,_⟩ := R.inputs l hd hD ps
  have hu := cost_nonneg L u 2
  have hv := cost_nonneg L v 3
  have hw := cost_nonneg L w 4
  have t : (↑(98:ℕ):ℝ) * max (normCost L (R.aCost d D L) 2)
      (max (normCost L (R.bCost d D L) 3) (normCost L (R.cCost d D L) 4)) ≤ R.poly d D L/L := by
    rw [← R.area l, mul_div_cancel_left₀ _ l.ne']
    norm_num only [Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have e := mul_le_mul_of_nonneg_right t (sq_nonneg s)
  obtain ⟨x,hx,kx⟩ := a.exists_limit
  exact ⟨fun b hb => (a.uniform b hb).trans e,x,hx,kx.trans e⟩
end Profile
end MWZ.Window.Late
