module
public import MWZ.OriginalModel

/-! Coefficient extraction by polarization of the original action, before
multiplication by propagating leg factors. A light gradient occurs at
most twice, each heavy charge at most once. -/
open Complex Clock
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original
abbrev G := Action.Grad

def actionPart (p : Window.Model) (t : ℝ) (x d e : G) (h b : ℂ) :=
  block (Window.metric t) x d e h b p.BG (conj p.BG) 0 p.M2 p.c p.α p.Λ p.l

def oddPart (p : Window.Model) (t : ℝ) (x d e : G) (h b : ℂ) :=
  (actionPart p t x d e h b - actionPart p t (-x) d e h b) / 2
def crossPart (p : Window.Model) (t : ℝ) (x y d e : G) (h b : ℂ) :=
  actionPart p t (x + y) d e h b - actionPart p t x d e h b - actionPart p t y d e h b

lemma odd_eq (p : Window.Model) (t : ℝ) (x d e : G) (h b : ℂ) :
    oddPart p t x d e h b =
    p.BG/p.Λ*(2*p.c*p.l*(x 0*b)-I*innerG (Window.metric t) x e) -
    conj p.BG/p.Λ*(2*(-(p.c:ℂ))*p.l*(x 0*h)-I*innerG (Window.metric t) x d) +
    1/(p.Λ:ℂ)*((-I)*(innerG (Window.metric t) x e*h-innerG (Window.metric t) x d*b)+
      2*p.c*p.l*(x 0*(h*b))) := by
  have neg (d : G) : innerG (Window.metric t) (-x) d = -innerG (Window.metric t) x d := by
    simp [innerG,Finset.sum_neg_distrib]
  have sq : Action.normSq (Window.metric t) (-x) = Action.normSq (Window.metric t) x := by
    simp [Action.normSq]
  unfold oddPart actionPart
  simp only [expand (g := Window.metric t) rfl _ _ _ _ _ _ _ _ _ _ _ _ _
    (ofReal_ne_zero.mpr p.scale_pos.ne'),neg,sq,Pi.neg_apply]
  ring

lemma cross_eq (p : Window.Model) (t : ℝ) (u v : Window.Vec) (U V : Mode) (d e : G) (h b : ℂ) :
    crossPart p t (components u U t) (components v V t) d e h b =
    -2*(p.c:ℂ)/(p.Λ:ℂ)^2 * grad (Window.scalar u v) U V t *
      (p.BG*b+conj p.BG*h+h*b) := by
  have add (x y d : G) : innerG (Window.metric t) (x+y) d =
      innerG (Window.metric t) x d + innerG (Window.metric t) y d := by
    simp [innerG,mul_add,add_mul,Finset.sum_add_distrib]
  unfold crossPart actionPart
  simp only [expand (g := Window.metric t) rfl _ _ _ _ _ _ _ _ _ _ _ _ _
    (ofReal_ne_zero.mpr p.scale_pos.ne'),add,Pi.add_apply]
  linear_combination -(p.c:ℂ)/(p.Λ:ℂ)^2 * (p.BG*b+conj p.BG*h+h*b) * (mixed_pair u v U V t)

def oneHeavy (f : G → G → ℂ → ℂ → ℂ) (dag : Bool) (d : G) (h : ℂ) :=
  if dag then f 0 d 0 h else f d 0 h 0

def mixAt (p : Window.Model) (dag : Bool) (u r : Window.Vec) (U H : Mode) : Clock.Wave :=
  fun t => oneHeavy (oddPart p t (components u U t)) dag (components r H t) (H.val t)
def directAt (p : Window.Model) (dag : Bool) (u v r : Window.Vec) (U V H : Mode) : Clock.Wave :=
  fun t => oneHeavy (crossPart p t (components u U t) (components v V t))
    dag (components r H t) (H.val t)
def currentAt (p : Window.Model) (u q r : Window.Vec) (U D E : Mode) : Clock.Wave :=
  fun t =>
    let F := oddPart p t (components u U t)
    let d := components q D t
    let e := components r E t
    F d e (D.val t) (E.val t) - F d 0 (D.val t) 0 - F 0 e 0 (E.val t)

variable (p : Window.Model) (dag : Bool) (u v q r : Window.Vec) (U V D E : Mode)
theorem mix_eq :
    mixAt p dag u r U E = fun t =>
      (if dag then p.BG/(p.Λ:ℂ) else -conj p.BG/(p.Λ:ℂ)) *
      mixing (if dag then p.c else -(p.c:ℂ)) p.l (Window.scalar u r) U E t := by
  have z (t : ℝ) (x : G) : innerG (Window.metric t) x 0 = 0 := by simp [innerG]
  funext t
  have eq : components u U t 0 = U.dot t := rfl
  cases dag <;> simp only [mixAt,oneHeavy,Bool.false_eq_true,↓reduceIte,
    odd_eq,z,contraction,eq,mixing] <;> ring

theorem direct_eq :
    directAt p dag u v r U V E = fun t =>
      (-2*(p.c:ℂ)/(p.Λ:ℂ)^2 * (if dag then p.BG else conj p.BG)) *
        direct (Window.scalar u v) U V E t := by
  funext t
  cases dag <;> simp only [directAt,oneHeavy,Bool.false_eq_true,↓reduceIte,cross_eq,direct] <;> ring

theorem current_eq :
    currentAt p u q r U D E = fun t =>
      (1/(p.Λ:ℂ)) * current p.c p.l (Window.scalar u r) (Window.scalar u q) U D E t := by
  have z (t : ℝ) (x : G) : innerG (Window.metric t) x 0 = 0 := by simp [innerG]
  funext t
  have eq : components u U t 0 = U.dot t := rfl
  simp only [currentAt,odd_eq,z,contraction,eq,current]
  ring

end MWZ.Original
