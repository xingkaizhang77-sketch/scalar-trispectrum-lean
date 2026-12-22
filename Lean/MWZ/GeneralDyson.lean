module
public import MWZ.GeneralDiffConfig
public import MWZ.SelectionProof

/-! Exact finite-window identity at the *actual* four external vectors.
The split C ledger treats the two Wick routings separately. No other
diagonal has to be nonzero in order to check the selected channel. -/
open Complex Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
@[expose] public noncomputable section
namespace MWZ.GeneralDyson
open MWZ.Window
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {d D s : ℝ} {K : Mom} {p : Model} {g : Action.Grad} {pot f v : Wave}

lemma regular (hd : 0<d) (cfg : GeneralDiff.Config d D K) (hs : 0<s)
    (eq : mag (K 0 + K 1) = s) : Window.Regular collapsed K := by
  intro i hi
  obtain ⟨r,b⟩ := Window.Late.routes i hi
  obtain ⟨band,z⟩ := Window.Late.permute r cfg.1 cfg.2.1 eq
  have m := hs.trans_eq z.symm
  have u := hd.trans_le (band 1 (by decide)).1
  have w := hd.trans_le (band 3 (by decide)).1
  cases a : i.d with
  | a => exact m
  | b => exact ⟨m,w⟩
  | c x y both =>
    cases both
    · exact ⟨m,u,w,by simp⟩
    · simp [a,Window.Late.allowed] at b
  | _ => simp [a,Window.Late.allowed] at b

lemma raw {n : ℕ} (G : Signs n → Times n → ℂ) : Tilt.tilt 0 G = G := by
  funext a y
  simp [Tilt.tilt,Tilt.switch]

lemma row (w : Cutoffs) (p : Model) (k : Mom) (q : Bool) (i : Pick)
    (b : Window.Late.allowed i = true) (eq : mag (k 0 + k 1) = s) :
    Tilt.graph p k (mode s p.m) 0 q w i = i.finish w p k q := by
  rw [← eq]
  cases i with
  | a x y => rw [Tilt.graph,raw]; rfl
  | b x y =>
    rw [Tilt.graph,raw,Window.segment,Pick.finish]
    apply congrArg (sk (window w))
    funext a t
    unfold rhsB weightB prop
    ring
  | c x y both =>
    cases both
    · rw [Tilt.graph,raw,Window.segment,Pick.finish]
      apply congrArg (sk (window w))
      funext a t
      simp only [rhsC,weightC,prop,Bool.false_eq_true,↓reduceIte,add_zero]
      ring
    · simp [Window.Late.allowed] at b
  | _ => simp [Window.Late.allowed] at b

lemma physical (w : Cutoffs) (p : Model) (cfg : GeneralDiff.Config d D K)
    (eq : mag (K 0 + K 1) = s) :
    Sample.channel p K (mode s p.m) 0 0 collapsed w = integrals collapsed w p K := by
  rw [Sample.same,Tilt.channel,integrals]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  obtain ⟨r,b⟩ := Window.Late.routes i hi
  exact row w p _ i.q i.d b (Window.Late.permute r cfg.1 cfg.2.1 eq).2

structure Readout (w : Cutoffs) (p : Model) (z : ℂ) (K : Mom) (s : ℝ) : Prop where
  selection : Selection.Proven
  checked : Window.Result (Selection.selected Selection.pair Link.ledger) w p z K
  selected : Sample.channel p K (mode s p.m) 0 0 collapsed w =
    orders (Selection.selected Selection.pair Link.ledger) w p z K
  split : Link.pureDyson w p z K + orders Link.ledger w p z K =
    Link.pureDyson w p z K + (Sample.channel p K (mode s p.m) 0 0 collapsed w +
      orders (Selection.rest Selection.pair Link.ledger) w p z K)

theorem read (w : Cutoffs) (h : EOM p g pot f v) (hd : 0<d)
    (cfg : GeneralDiff.Config d D K) (hs : 0<s) (eq : mag (K 0 + K 1) = s) :
    Readout w p (f 0) K s := by
  have proof := Selection.prove
  have r := regular hd cfg hs eq
  have a := Selection.compare proof.ab (assemble h collapsed w K)
    (by rw [proof.ab.comparison]; exact r)
  have e := (physical w p cfg eq).trans a.2.symm
  refine ⟨proof,a.1,e,?_⟩
  rw [Selection.partition Selection.pair Link.ledger,e]
end MWZ.GeneralDyson

namespace MWZ.GeneralDyson
open MWZ.Window
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {d D s : ℝ} {K : Mom} {p : Model} {g : Action.Grad} {pot f v : Wave}

/-- The real convergence factor operates on each interaction in the
Dyson expansion. Free lines and external waves remain unchanged. -/
def damp {n : ℕ} (e : ℝ) (u : Weights n) : Weights n :=
  {u with V := fun j t => (Real.exp (-(e * ‖t‖)) : ℂ) * u.V j t}

lemma factor {n : ℕ} (L : Layout n) (u : Weights n) (e : ℝ) :
    reading L (damp e u) = Tilt.tilt e (reading L u) := by
  funext a t
  have eq : vertexProduct (damp e u) a t = Tilt.switch e t * vertexProduct u a t := by
    rw [Tilt.product,vertexProduct,vertexProduct,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [damp]
    ring
  have b : bond (damp e u) a t = bond u a t := by
    funext k
    cases k <;> rfl
  rw [Tilt.tilt,reading,reading,b,eq,mul_assoc]

lemma weighted {n : ℕ} {L : Layout n} {u : Weights n} {w : Cutoffs}
    {F : Signs n → Times n → ℂ} (h : Checked w L u F) (l : L.Valid) (e : ℝ) :
    dyson (window w) L (damp e u) = sk (window w) (Tilt.tilt e F) := by
  have eq : reading L u = F := by
    funext a t
    exact (entry_ok l u 1 a t).symm.trans (h.each 1 a t)
  rw [order_to_sk _ l,factor,eq]

lemma weighted_row (w : Cutoffs) (p : Model) (k : Mom) (q : Bool) (i : Pick)
    (b : Window.Late.allowed i = true) (eq : mag (k 0 + k 1) = s) (e : ℝ) :
    Tilt.graph p k (mode s p.m) e q w i =
      sk (window w) (Tilt.tilt e ((i.make k q).F p)) := by
  rw [← eq]
  cases i with
  | a x y =>
    rw [Tilt.graph,Window.segment]
    apply congrArg (sk (window w))
    funext a t
    simp only [Tilt.tilt,Pick.make,mul_assoc]
    rfl
  | b x y =>
    rw [Tilt.graph,Window.segment]
    apply congrArg (sk (window w))
    funext a t
    simp only [Tilt.tilt,Pick.make,rhsB,weightB,prop]
    ring
  | c x y both =>
    cases both
    · rw [Tilt.graph,Window.segment]
      apply congrArg (sk (window w))
      funext a t
      simp only [Tilt.tilt,Pick.make,rhsC,weightC,prop,Bool.false_eq_true,↓reduceIte,add_zero]
      ring
    · simp [Window.Late.allowed] at b
  | _ => simp [Window.Late.allowed] at b

lemma valid (i : Item) (K : Mom) : (i.job K).L.Valid := by
  rcases i with ⟨r,q,j⟩
  cases j with
  | a => exact validA
  | b => exact validB
  | c => exact validC
  | d => exact validD
  | e => exact validE
  | t => exact validT
  | u => exact validU

def switched (S : List Item) (w : Cutoffs) (p : Model) (z : ℂ) (K : Mom) (e : ℝ) :=
  (S.map fun i => dyson (window w) (i.job K).L (damp e (input p z (i.job K).s))).sum

theorem Readout.regulated {w : Cutoffs} {z : ℂ} (r : Readout w p z K s)
    (cfg : GeneralDiff.Config d D K) (eq : mag (K 0 + K 1) = s) (e : ℝ) :
    Sample.channel p K (mode s p.m) e 0 collapsed w =
      switched (Selection.selected Selection.pair Link.ledger) w p z K e := by
  have a := r.checked.1
  rw [r.selection.ab.comparison] at a
  rw [r.selection.ab.comparison,Sample.same,Tilt.channel,switched]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  obtain ⟨x,b⟩ := Window.Late.routes i hi
  rw [weighted (a i hi).2 (valid i K)]
  exact weighted_row w p _ i.q i.d b (Window.Late.permute x cfg.1 cfg.2.1 eq).2 e

end MWZ.GeneralDyson
