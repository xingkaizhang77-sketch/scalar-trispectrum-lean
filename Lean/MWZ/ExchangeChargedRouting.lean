module
public import MWZ.ExchangeChargedPair
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t u r : ℝ → ℝ} {d D : ℝ}

lemma Range.scales (hh : Range h d D) (hd : 0<d) : Scales h (fun _ => 1) := by
  refine ⟨⟨hh.2,tendsto_const_nhds⟩,d,max D 1,hd,fun q => ?_⟩
  exact ⟨(hh.1 q).1,(hh.1 q).2.trans (le_max_left _ _),by simp⟩

lemma separation {x y : ℝ} (b : Bool) (hx : 0<x) (h : x<y) :
    (x:ℂ)^2 + (speed b * y)^2 ≠ 0 := by
  have z : x^2-y^2 ≠ 0 := by nlinarith
  have w : (x:ℂ)^2-(y:ℂ)^2 ≠ 0 := by exact_mod_cast z
  rw [speed,mul_pow,mul_pow,Dyson.branch_sq,neg_sq,I_sq]
  simpa [sub_eq_add_neg] using w

lemma separated {x y : ℝ} (a b : Bool) (hx : 0<x) (h : x<y) :
    speed a * x + speed b * y ≠ 0 := by
  intro e
  apply separation b hx h
  rw [eq_neg_of_add_eq_zero_right e,neg_sq,speed,mul_pow,mul_pow,
    Dyson.branch_sq,neg_sq,I_sq]
  ring

variable {i : ℝ → Vec}
/-- `c=false` represents graph (b); `c=true` represents either attachment of (c). -/
def source (p : Model) (c : Bool) (h t : ℝ) (i : Vec) (b : Bool) : Wave :=
  if c then fun y => vel (Dyson.leg t b).v y * ExchangeBox.rawLimit p i b y
  else Attach.sourceB p h t (mag i) b

def forcing (p : Model) (c : Bool) (h t : ℝ → ℝ) (i : ℝ → Vec) (b : Bool) (q : ℝ) :=
  source p c (h q) (t q) (i q) b

theorem routing (hp : Physical p P) (ha : p.α ≠ 0) (a c : Bool)
    (dr : Tendsto r pos0 (𝓝 (r 0))) (j : r 0=h 0)
    (hd : 0<d) (hh : Range h d D) (ht : Range t d D) (hi : Range (fun q => mag (i q)) d D)
    (hit : ∀ q, h q < t q + mag (i q)) : Routed p P a r h (forcing p c h t i) := by
  intro b
  have ph := (hh.scales hd).pos
  obtain ⟨C,g⟩ := moving_free p a ph hh.2
  have hn (q) : (h q:ℂ)^2 + twist b t (fun q => mag (i q)) q ^ 2 ≠ 0 :=
    separation b (ph q) (hit q)
  have hs : freqAt r a 0 + twist b t (fun q => mag (i q)) 0 ≠ 0 := by
    rw [freqAt,j]
    exact separated a b (ph 0) (hit 0)
  cases c
  · exact sourceB p b hh.2 ht.2 ((ht.scales hd).pos 0) hi.2 ((hi.scales hd).pos 0)
      (sourceStable hp ha a g (freq_at a dr) (phase_twist b ht.2 hi.2) hn hs)
  exact sourceC hp ha a b g (freq_at a dr) ht.2 ((ht.scales hd).pos 0) (hi.scales hd) hn hs

end MWZ.ExchangeCharged
