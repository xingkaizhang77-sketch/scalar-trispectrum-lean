module
public import MWZ.BDSeparate
/-! Reindex the finite SK sum and the product measure together.
The ordered hard propagators stay inside their respective halves. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable {n u v : ℕ} (w : Cutoffs) (e : Fin u ⊕ Fin v ≃ Fin n)
def fst (i : Fin u) := e (.inl i)
def snd (i : Fin v) := e (.inr i)
lemma split_measure (f : Times u → ℂ) (g : Times v → ℂ) :
    (∫ t, f (t ∘ fst e) * g (t ∘ snd e) ∂base (window w) n) =
      (∫ t, f t ∂base (window w) u) * ∫ t, g t ∂base (window w) v := by
  let μ := window w
  let P (t : (Fin u ⊕ Fin v) → ℝ) := f (t ∘ Sum.inl) * g (t ∘ Sum.inr)
  have a := (measurePreserving_piCongrLeft (α := fun _ : Fin u ⊕ Fin v => ℝ)
    (fun _ => μ) e.symm).integral_comp' P
  have h (t : Times n) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm t = t ∘ e := by
    funext i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm t (e i)
  simp_rw [h] at a
  have b := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin u ⊕ Fin v => ℝ)
    (fun _ => μ)).integral_comp' (fun z => f z.1 * g z.2)
  exact a.trans (b.trans (integral_prod_mul f g))

abbrev Weight (n : ℕ) := Signs n → Times n → ℂ

def psi (s m : ℝ) (b : Bool) (x : ℝ) :=
  if b then approxMode s m x else conj (approxMode s m x)

def half (F : Weight n) (i : Fin n) (s m : ℝ) (b : Bool) (a : Signs n) :=
  ∫ x, F a x * psi s m b (x i) ∂base (window w) n

def product (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (s m : ℝ) (flip : Bool) :=
  if flip then
    ∑ b : Bool, (∑ a, half w F i s m b a) *
      (∑ a, if a j = b then half w G j s m (!b) a else 0)
  else
    ∑ b : Bool, (∑ a, if !(a i) = b then half w F i s m b a else 0) *
      (∑ a, half w G j s m (!b) a)

lemma collect (f : Bool → Signs u → ℂ) (g : Bool → Signs v → ℂ) (i : Fin u) (j : Fin v)
    (flip : Bool) :
    (∑ a : Signs u, ∑ b : Signs v,
      let c := if flip then b j else !(a i)
      f c a * g (!c) b) =
    if flip then ∑ c : Bool, (∑ a, f c a) * (∑ b, if b j = c then g (!c) b else 0)
    else ∑ c : Bool, (∑ a, if !(a i) = c then f c a else 0) * (∑ b, g (!c) b) := by
  cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  all_goals
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
  · cases a i <;> simp
  · cases b j <;> simp

theorem factorize {H : Weight n} (F : Weight u) (G : Weight v)
    (i : Fin u) (j : Fin v) (flip : Bool) (m : ℝ)
    {s K L : ℝ} (hs : 0 < s) (hK : 0 < K) (hL : 0 < L)
    (weight : ∀ a t, H a t = F (a ∘ fst e) (t ∘ fst e) * G (a ∘ snd e) (t ∘ snd e)) :
    sk (window w) (fun a t => H a t * projected m s K L flip a t (fst e i) (snd e j)) =
      product w F G i j s m flip := by
  let E : Signs n ≃ Signs u × Signs v :=
    (e.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumPiEquivProdPi (fun _ => Bool))
  unfold product
  rw [← collect (half w F i s m) (half w G j s m) i j flip,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E _ _ fun a => ?_
  let c : Bool := if flip then (a ∘ snd e) j else !((a ∘ fst e) i)
  have b := split_measure w e (fun x => F (a ∘ fst e) x * psi s m c (x i))
    (fun y => G (a ∘ snd e) y * psi s m (!c) (y j))
  refine Eq.trans ?_ b
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  have neg (i : Fin n) : t i < 0 := (Dyson.conformal w).negative _ (ht i (mem_univ _))
  have y := expanded (m := m) hs hK hL (neg (fst e i)) (neg (snd e j))
  rw [weight,projected,y.1,y.2]
  simp only [psi,c,Function.comp_apply]
  cases flip <;> cases a (fst e i) <;> cases a (snd e j) <;> simp [propagator] <;> ring
end MWZ.Window.Split
