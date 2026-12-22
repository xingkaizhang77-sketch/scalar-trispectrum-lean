module
public import MWZ.FluxCancel
import all Clock.BDModeWindow
/-! Fubini on the ordered correction with the full hard propagators.
The earlier hard scale is placed in the inner integral in either routing. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split
variable (w : Cutoffs) {n u v : ℕ} (m : ℝ)
def kernel (a : Bool) (x : ℝ) (b : Bool) (t : ℝ) : ℂ :=
  if a = b ∧ t < x then MWZ.sign a * jump m 1 x t else 0

lemma change_order (f : Bool) (a b : Bool) (x t : ℝ) :
    (if a = b then (((if t < x then 1 else 0) - (if f then 1 else 0)) * MWZ.sign a *
      jump m 1 x t) else 0) =
    if f then kernel m b t a x else kernel m a x b t := by
  by_cases h : a = b
  · subst b
    cases f
    · by_cases h : t < x <;> simp [kernel,h]
    · rcases lt_trichotomy x t with k|k|k
      · simp [kernel,jump,k,not_lt.mpr k.le]
        ring
      · subst t
        simp [kernel,jump,mul_comm]
      · simp [kernel,k,not_lt.mpr k.le]
  · simp [h,Ne.symm h,kernel]

lemma reg (m : ℝ) (f : Bool) (a : Signs n) (i j : Fin n) :
    ContinuousOn (fun t => ordered m f a t i j) (box w n) := by
  let U := approxMode 1 m
  have c (r : Fin n) : ContinuousOn (fun t : Times n => U (t r)) (box w n) :=
    (approx_cont m one_pos).comp (continuous_apply r).continuousOn
      (fun _ ht => (Dyson.conformal w).negative _ (ht r (mem_univ _)))
  let P := fun t : Times n => propagator f (a i) (a j)
    (U (t i)*conj (U (t j))) (conj (U (t i))*U (t j))
  have r : ContinuousOn P (box w n) := by
    have h := (c i).mul (c j).star
    have k := (c i).star.mul (c j)
    unfold P
    cases f <;> cases a i <;> cases a j <;> first | exact h | exact k
  apply ((line_reg (approx_cont m one_pos) a i j).sub r).congr
  intro t _
  simp only [Pi.sub_apply,P,Dline,heavy_eq,U,Split.ordered,jump]
  cases f <;> cases a i <;> cases a j <;> by_cases h : t j < t i <;>
    simp [propagator,MWZ.sign,h]

def act (F : Weight u) (i : Fin u) (b : Bool) (t : ℝ) :=
  ∑ a : Signs u, ∫ x, F a x * kernel m (a i) (x i) b t ∂base (window w) u

def against (G : Weight v) (j : Fin v) (B : Bool → Wave) :=
  ∑ b : Signs v, ∫ y, G b y * B (b j) (y j) ∂base (window w) v

variable (e : Fin u ⊕ Fin v ≃ Fin n)

lemma under {H : Times n → ℂ} (h : Integrable H (base (window w) n))
    (G : Times u → Times v → ℂ) (k : ∀ t, H t = G (t ∘ fst e) (t ∘ snd e)) :
    (∫ t, H t ∂base (window w) n) =
      ∫ y, ∫ x, G x y ∂base (window w) u ∂base (window w) v ∧
    Integrable (fun y => ∫ x, G x y ∂base (window w) u) (base (window w) v) := by
  let μ := window w
  let E := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  let P := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin u ⊕ Fin v => ℝ)
  have r := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin u ⊕ Fin v => ℝ)
    (fun _ => μ)).comp (measurePreserving_piCongrLeft (α := fun _ : Fin u ⊕ Fin v => ℝ) (fun _ => μ) e.symm)
  let Z := E.trans P
  have z : H = Function.uncurry G ∘ Z := by
    funext t
    have l : E t = t ∘ e := by
      funext i
      rw [show E = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm by rfl,
        MeasurableEquiv.coe_piCongrLeft]
      simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm t (e i)
    rw [k,Function.comp_apply,show Z t = P (E t) by rfl,l]
    rfl
  rw [z] at h ⊢
  have i := (r.integrable_comp_emb Z.measurableEmbedding).mp h
  exact ⟨(MeasurePreserving.integral_comp' (f := Z) r (Function.uncurry G)).trans
    (integral_prod_symm _ i),i.integral_prod_right⟩

lemma reindex {H : Weight n} (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (h : ∀ a, Integrable (H a) (base (window w) n))
    (eq : ∀ a t, H a t = G (a ∘ snd e) (t ∘ snd e) *
      (F (a ∘ fst e) (t ∘ fst e) *
        kernel m (a (fst e i)) (t (fst e i)) (a (snd e j)) (t (snd e j)))) :
    sk (window w) H = against w G j (act w m F i) := by
  let E : Signs n ≃ Signs u × Signs v :=
    (e.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumPiEquivProdPi (fun _ => Bool))
  let T := fun (b : Signs v) (a : Signs u) (y : Times v) (x : Times u) =>
     G b y * (F a x * kernel m (a i) (x i) (b j) (y j))
  have t (a : Signs n) := under w e (h a) (fun x y => T (E a).2 (E a).1 y x) (eq a)
  have l (a : Signs u) (b : Signs v) :
      Integrable (fun y => ∫ x, T b a y x ∂base (window w) u) (base (window w) v) := by
    have r := (t (E.symm (a,b))).2
    rw [E.apply_symm_apply] at r
    exact r
  let U (z : Signs u × Signs v) :=
    ∫ y, ∫ x, T z.2 z.1 y x ∂base (window w) u ∂base (window w) v
  rw [MWZ.Window.sk,show (∑ a, ∫ t, H a t ∂base (window w) n) = ∑ z, U z from
    Fintype.sum_equiv E _ _ fun a => (t a).1,Fintype.sum_prod_type,Finset.sum_comm,against]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold U
  rw [← integral_finsetSum Finset.univ (f := fun a y => ∫ x, T b a y x ∂base (window w) u)
    (fun a _ => l a b)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [T,integral_const_mul,act,Finset.mul_sum]

def run (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v) (f : Bool) :=
  if f then against w F i (act w m G j) else against w G j (act w m F i)

lemma both {H : Weight n} (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (f : Bool) (h : MWZ.Window.Late.Regular H)
    (weight : ∀ a t, H a t = F (a ∘ fst e) (t ∘ fst e) * G (a ∘ snd e) (t ∘ snd e)) :
    sk (window w) (fun a t => H a t * Split.ordered m f a t (fst e i) (snd e j)) =
      run w m F G i j f := by
  have z (a : Signs n) := on_box ((h w a).mul (reg w m f a (fst e i) (snd e j)))
  cases f
  · apply reindex w m e F G i j z
    intro a t
    simp only [Pi.mul_apply]
    rw [weight,Split.ordered,change_order]
    simp only [Bool.false_eq_true,ite_false]
    ring
  · apply reindex w m ((Equiv.sumComm _ _).trans e) G F j i z
    intro a t
    simp only [Pi.mul_apply]
    rw [weight,Split.ordered,change_order]
    simp only [ite_true]
    rw [mul_assoc]
    rfl
end MWZ.Order
