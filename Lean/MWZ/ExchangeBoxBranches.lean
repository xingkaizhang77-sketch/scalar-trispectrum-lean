module
public import MWZ.ExchangeBoxArms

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

lemma finish {n : ℕ} (b : Bool) (l : Fin n) (A : Bool → Times n → Wave)
    (reg : ∀ u, Major (A u))
    (cont : ∀ u t, Tilt.neg t → Tendsto (A u t) pos0 (𝓝 (A u t 0)))
    (z : Over (fun t q => (∑ u, A u t q)*centered p b (t l) q)) :
    AtEnds e v (fun t q => (∑ u, A u t q)*centered p b (t l) q)
      (fun t => (∑ u, A u t 0)*Attach.wave p v (t l)) := by
  apply integrate_first he z
  · obtain ⟨_,_,_,a⟩ := ((reg true).add (reg false)).mul (soft hp ha b l)
    simp only [Fintype.sum_bool]
    exact a.mono fun _ y => y.1
  · intro t ht
    apply identify (B := (∑ u, A u t 0)*Attach.wave p (-v) (t l))
      (show v ≠ 0 by
        have m : 0<p.m := Action.mu_pos p.principal
        intro h;rw [h] at hv;nlinarith)
    exact Attach.residual hp ha hv (ht l)
      (tendsto_finsetSum Finset.univ (fun u _ => cont u t ht)) b

variable (sh : Shape K i j k)
include sh

theorem charged_ends (z : Option Bool) (a : Bool) :
    AtEnds e v (chargedF p K z a)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1)) :=
  finish hp ha hv he a 1 (fun b t _ => HB p K true z ![b,a] t)
    (fun b => fixed (fun _ => Boxes.bHard (pair sh) z ![b,a]) (bHard sh z ![b,a]))
    (fun _ _ _ => tendsto_const_nhds) (charged_over hp ha sh z a)

theorem neutral_ends (s d a : Bool) :
    AtEnds e v (neutralF p K s d a)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0)) :=
  finish hp ha hv he a 0 (fun b t _ => HE p K true s d ![a,b] t)
    (fun b => fixed (fun _ => Boxes.eHard (hard2 sh) s d ![a,b]) (eHard sh s d ![a,b]))
    (fun _ _ _ => tendsto_const_nhds) (neutral_over hp ha sh s d a)

theorem path_ends (d a b : Bool) :
    AtEnds e v (pathF p K d a b)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) :=
  finish hp ha hv he b 1 (fun c t _ => leftC p K true d ![a,b,c] t)
    (fun c => fixed (fun _ => Boxes.left (pair sh) (hard1 sh) d ![a,b,c]) (left sh d ![a,b,c]))
    (fun _ _ _ => tendsto_const_nhds) (path_over hp ha sh d a b)

theorem other_ends (d a b : Bool) :
    AtEnds e v (otherF p K d a b)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) * Attach.wave p v (t 0)) :=
  finish hp ha hv he a 0 (fun c t q => rightC p (Attach.route K q) true d ![a,b,c] t)
    (fun c => right sh d ![a,b,c])
    (fun c t ht => Attach.moving p (hard0 sh) true d ![a,b,c] t ht) (other_over hp ha sh d a b)

end MWZ.ExchangeBox
