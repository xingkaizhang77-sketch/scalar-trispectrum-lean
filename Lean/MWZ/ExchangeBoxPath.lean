module
public import MWZ.ExchangeBoxPathBounds

/-! Apply the endpoint estimates to the actual soft modes in the four
hard integrals. No large-mass expansion and no compact-time approximation. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {p : Model} {P : Bool → Wave} {K : Mom} {i j k e v : ℝ}
variable (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2 = p.m^2) (he : 0 < e)
include hp ha hv he

lemma finish_path {n : ℕ} (b : Bool) (l : Fin n) (A : Bool → Times n → Wave)
    (A₀ : Bool → Times n → ℂ)
    (reg : ∀ᶠ q in pos0, ∀ b w, ContinuousOn (fun t => A b t q) (box w n))
    (cont : ∀ u t, Tilt.neg t → Tendsto (A u t) pos0 (𝓝 (A₀ u t)))
    (z : Over (fun t q => (∑ u, A u t q)*centered p b (t l) q)) :
    AtEnds e v (fun t q => (∑ u, A u t q)*centered p b (t l) q)
      (fun t => (∑ u, A₀ u t)*Attach.wave p v (t l)) := by
  apply integrate_first he z
  · obtain ⟨_,_,_,r⟩ := soft hp ha b l
    filter_upwards [reg,r] with q c s
    intro w
    simp only [Fintype.sum_bool]
    exact ((c true w).add (c false w)).mul (s.1 w)
  · intro t ht
    apply identify (B := (∑ u, A₀ u t)*Attach.wave p (-v) (t l))
      (show v ≠ 0 by
        have m : 0<p.m := Action.mu_pos p.principal
        intro h;rw [h] at hv;nlinarith)
    exact Attach.residual hp ha hv (ht l)
      (tendsto_finsetSum Finset.univ (fun u _ => cont u t ht)) b

variable (sh : Shape K i j k) {X : ℝ → Mom} (h : Tendsto X pos0 (𝓝 K))
include sh h

theorem charged_move_ends (z : Option Bool) (a : Bool) :
    AtEnds e v (fun t q => chargedF p (X q) z a t q)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1)) := by
  refine finish_path hp ha hv he a 1 (fun b t q => HB p (X q) true z ![b,a] t)
    (fun b t => HB p K true z ![b,a] t) ?_
    (fun b t ht => moveB p sh h z ![b,a] t ht) (charged_path_over hp ha sh h z a)
  obtain ⟨_,_,r⟩ := controls sh h
  filter_upwards [r] with q u
  intro b w
  exact Boxes.bHard u.link z ![b,a]

theorem neutral_move_ends (s d a : Bool) :
    AtEnds e v (fun t q => neutralF p (X q) s d a t q)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0)) := by
  refine finish_path hp ha hv he a 0 (fun b t q => HE p (X q) true s d ![a,b] t)
    (fun b t => HE p K true s d ![a,b] t) ?_
    (fun b t ht => moveE p sh h s d ![a,b] t ht) (neutral_path_over hp ha sh h s d a)
  obtain ⟨_,_,r⟩ := controls sh h
  filter_upwards [r] with q u
  intro b w
  exact Boxes.eHard (u.lo.trans_le u.z.1) s d ![a,b]

theorem path_move_ends (d a b : Bool) :
    AtEnds e v (fun t q => pathF p (X q) d a b t q)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) := by
  refine finish_path hp ha hv he b 1 (fun c t q => leftC p (X q) true d ![a,b,c] t)
    (fun c t => leftC p K true d ![a,b,c] t) ?_
    (fun c t ht => moveL p sh h d ![a,b,c] t ht) (path_path_over hp ha sh h d a b)
  obtain ⟨_,_,r⟩ := controls sh h
  filter_upwards [r] with q u
  intro c w
  exact Boxes.left u.link (u.lo.trans_le u.y.1) d ![a,b,c]

theorem other_move_ends (d a b : Bool) :
    AtEnds e v (fun t q => otherF p (X q) d a b t q)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) *
        Attach.wave p v (t 0)) := by
  refine finish_path hp ha hv he a 0 (fun c t q => rightC p (Attach.route (X q) q) true d ![a,b,c] t)
    (fun c t => rightC p (Attach.route K 0) true d ![a,b,c] t) ?_
    (fun c t ht => moveR p sh h d ![a,b,c] t ht) (other_path_over hp ha sh h d a b)
  obtain ⟨_,_,r⟩ := controls sh h
  filter_upwards [r] with q u
  intro c w
  exact ((Boxes.cHard (p:=p) (K:=X q) d ![a,b,c]).mul
    (Boxes.massive p u.moved ![a,b,c] 0 1)).mul
    (Boxes.massive p (u.lo.trans_le u.y.1) ![a,b,c] 1 2)

end MWZ.ExchangeBox
