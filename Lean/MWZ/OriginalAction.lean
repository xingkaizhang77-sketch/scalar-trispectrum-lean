module
public import MWZ.OriginalVertex

/-! Isolate all terms containing both an inflaton fluctuation and a
heavy fluctuation in the unrotated action. At this stage conjugate
fields are independent slots, as in MWZ.Action.original. -/
open Clock Clock.Bulk Complex
@[expose] public noncomputable section
namespace MWZ.Original

def innerG (g x y : Action.Grad) := ∑ i, g i * x i * y i
def background (l Λ : ℂ) : Action.Grad := fun i => if i = 0 then l*Λ else 0

def block (g x d e : Action.Grad) (h b H B V m c α Λ l : ℂ) :=
  let L (p : Action.Grad) := Action.original g p d e (H+h) (B+b) V m c α Λ -
                            Action.original g p 0 0 H B V m c α Λ
  L (background l Λ + x) - L (background l Λ)

/-- h,b are fluctuations, H,B the constant backgrounds. The three
brackets are mixing, the cubic current, and the derivative square
(including its quartic part). No soft or large-parameter limit. -/
theorem expand {g : Action.Grad} (hg : g 0 = -1) (x d e : Action.Grad)
    (h b H B V m c α Λ l : ℂ) (hn : Λ ≠ 0) :
    block g x d e h b H B V m c α Λ l =
    H/Λ*(2*c*l*(x 0*b)-I*innerG g x e) -
    B/Λ*(2*(-c)*l*(x 0*h)-I*innerG g x d) +
    1/Λ*((-I)*(innerG g x e*h-innerG g x d*b)+2*c*l*(x 0*(h*b))) -
    c/Λ^2*Action.normSq g x*(H*b+B*h+h*b) := by
  have hh : innerG g x (background l Λ) = -1 * x 0 * (l*Λ) := by
    simp [innerG,background,hg]
  have a : block g x d e h b H B V m c α Λ l =
      -I/Λ*((H+h)*innerG g x e - (B+b)*innerG g x d) -
        c/Λ^2*(2*innerG g x (background l Λ) + Action.normSq g x)*(H*b+B*h+h*b) := by
    simp only [block,Action.original,Pi.add_apply,Pi.zero_apply,add_sub_add_comm,
      sub_sub_sub_cancel_left,sub_self,zero_add]
    simp only [innerG,Action.normSq,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [a,hh]
  field_simp
  ring

/-- Fourier gradients with the cosmic derivative in the first component. -/
def components (k : Window.Vec) (U : Mode) (t : ℝ) : Action.Grad :=
  Fin.cons (U.dot t) (fun i => I*(k i:ℂ)*U.val t)

theorem contraction (p q : Window.Vec) (U V : Mode) (t : ℝ) :
    innerG (Window.metric t) (components p U t) (components q V t) =
    grad (Window.scalar p q) U V t := by
  simp [innerG,Window.metric,components,Window.scalar,grad,Fin.sum_univ_succ]
  ring_nf
  simp [I_sq]
  ring

theorem mixed_pair (p q : Window.Vec) (U V : Mode) (t : ℝ) :
    Action.normSq (Window.metric t) (components p U t + components q V t) -
    Action.normSq (Window.metric t) (components p U t) -
    Action.normSq (Window.metric t) (components q V t) =
      2*grad (Window.scalar p q) U V t := by
  rw [← contraction]
  simp only [Action.normSq,innerG,Pi.add_apply,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def fourierBlock (p q r : Window.Vec) (U D E : Mode) (H B V m c α Λ l : ℂ) : Wave :=
  fun t => block (Window.metric t) (components p U t) (components q D t) (components r E t)
    (D.val t) (E.val t) H B V m c α Λ l

theorem fourier (p q r : Window.Vec) (U D E : Mode)
    (H B V m c α Λ l : ℂ) (hn : Λ ≠ 0) (t : ℝ) :
    fourierBlock p q r U D E H B V m c α Λ l t =
      H/Λ * mixing c l (Window.scalar p r) U E t -
      B/Λ * mixing (-c) l (Window.scalar p q) U D t +
      1/Λ * current c l (Window.scalar p r) (Window.scalar p q) U D E t -
      c/Λ^2 * (H * direct (Window.scalar p p) U U E t +
        B * direct (Window.scalar p p) U U D t + neutral (Window.scalar p p) U U D E t) := by
  have yy : Action.normSq (Window.metric t) (components p U t) =
      grad (Window.scalar p p) U U t := by
    rw [← contraction]
    simp only [innerG,Action.normSq,sq,mul_assoc]
  unfold fourierBlock
  rw [expand (by rfl) _ _ _ _ _ _ _ _ _ _ _ _ _ hn,contraction,contraction,yy]
  have eq : components p U t 0 = U.dot t := rfl
  rw [eq]
  unfold mixing current direct neutral
  ring

/-- Endpoint integrability of the entire mixed action evaluated on
the modes, with both charge slots and without a late subtraction. -/
theorem block_bound (p q r : Window.Vec) {U D E : Mode}
    (u : LightOK U) (d : HeavyOK D) (e : HeavyOK E)
    (H B V m c α Λ l : ℂ) (hn : Λ ≠ 0) :
    Falls 7 (fourierBlock p q r U D E H B V m c α Λ l) := by
  rw [show fourierBlock p q r U D E H B V m c α Λ l = _ from
    funext (fourier p q r U D E H B V m c α Λ l hn)]
  exact ((((mixing_bound c l _ u e).scale _).sub
    ((mixing_bound (-c) l _ u d).scale _)).add
    (((current_bound c l _ _ u d e).weaken (m := 7) (by decide)).scale _)).sub
    (((((direct_bound _ u u e).scale _).add ((direct_bound _ u u d).scale _)).add
      ((neutral_bound _ u u d e).weaken (m := 7) (by decide))).scale _)

end MWZ.Original
