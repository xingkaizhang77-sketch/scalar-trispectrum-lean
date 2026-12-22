module
public import MWZ.OrigLeading

/-! Test the reduction against coefficients extracted from the original
action, including the relative sign of the direct and mixed vertices.
Use a soft σ and a hard σ† at the current, hence σ at the mixing end. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

variable (P : MWZ.Window.Model) (p : MWZ.Window.Vec)
variable (s : ℂ) (hs : s^2 = 1)

def mixingTerm (H : Mode) (a b : ℝ) :=
  ∫ x in a..b, measureVertex (mixAt P false p (-p)
    (lightMode (external (MWZ.Window.mag p) s hs)) H) x

def coupled (P : MWZ.Window.Model) := 2*(P.c:ℂ)*conj P.BG/P.Λ

def forcing (l r : ℝ) (s : ℂ) (hs : s^2 = 1) (f : Wave) (a b : ℝ) :=
  ∫ x in a..b, InIn.density f (drive l r s hs) x

lemma on_piece {H : Mode} (h : CorrectDot H) (j : Reg H.dot) (f : Wave)
    (e : ∀ x < 0, H.val x = power (ix P.l) x*f x) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    let r := MWZ.Window.mag p
    let U := external r s hs
    mixingTerm P p s hs H a b =
      coupled P * forcing P.l r s hs f a b +
        I * conj P.BG/P.Λ * (surface U H b - surface U H a) := by
  intro r U
  have g : (∫ x in a..b, measureVertex (residual (-(P.c:ℂ)) P.l U H) x) =
      -2*(P.c:ℂ)*forcing P.l r s hs f a b := by
    rw [forcing,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [measureVertex,residual,lightMode,InIn.density,drive,Pi.smul_apply,
      smul_eq_mul,Pi.mul_apply,e x (InIn.negInterval ha hb hx),U]
    ring
  rw [mixingTerm,from_action P false p U rfl h j ha hb]
  simp only [Bool.false_eq_true,↓reduceIte,g,coupled]
  ring

/-- The weak derivative convention is used only for the same-branch
line. The delta term is paired with the light test and its coefficient
is fixed by the normalized Wronskian, including the phase derivatives. -/
theorem ordered_mixing {k m : ℝ} (K : Kernel k (Δ m)) (hm : m ≠ 0)
    (dot : Bool) {a u b : ℝ} (ha : a < 0) (hu : u < 0) (hb : b < 0) :
    let r := MWZ.Window.mag p
    let U := external r s hs
    let L := sideL K P.l dot u
    let R := sideR K P.l dot u
    let A := selectEnd dot (rotateLeg (-P.l) K.u K.du) u
    let B := selectEnd dot (rotateLeg (-P.l) K.v K.dv) u
    mixingTerm P p s hs L a u + mixingTerm P p s hs R u b +
       I * conj P.BG/P.Λ * (if dot then (lightMode U).dot u else 0) =
    coupled P * (forcing P.l r s hs (fun x => A*K.v x) a u +
      forcing P.l r s hs (fun x => B*K.u x) u b) +
      I * conj P.BG/P.Λ * (surface U R b - surface U L a) := by
  intro r U L R A B
  have q (v d : Wave) (h : InIn.Free k (Δ m) v d) (D : ℂ) :=
    scaled (H := rotateLeg P.l v d) (fun _ hx => rotate_derivative P.l h hx)
      (rotate_ok P.l hm h).dot.reg D
  have i : CorrectDot L ∧ Reg L.dot := q _ _ K.hv A
  have j : CorrectDot R ∧ Reg R.dot := q _ _ K.hu B
  have fst : ∀ x < 0, L.val x = power (ix P.l) x*(A*K.v x) := by
    intro x _
    change A * (power (ix P.l) x * K.v x) = _
    ring
  have snd : ∀ x < 0, R.val x = power (ix P.l) x*(B*K.u x) := by
    intro x _
    change B * (power (ix P.l) x * K.u x) = _
    ring
  have key := ordered_contact K P.l U dot hm ha hu hb
  change regular U L R a u b + _ = surface U R b - surface U L a at key
  rw [regular,ibp U ha hu i.1 i.2,ibp U hu hb j.1 j.2] at key
  rw [on_piece P p s hs i.1 i.2 _ fst ha hu,on_piece P p s hs j.1 j.2 _ snd hu hb,← key]
  dsimp only [U,r]
  ring

theorem direct_action (z : ℂ) (x : ℝ) :
    let U := external (MWZ.Window.mag p) s hs
    measureVertex (directAt P false p (-p) 0 (lightMode U) (lightMode U)
      (softLeg z (ix P.l))) x =
      -(coupled P / P.Λ) * measureVertex (direct (-U.k^2) (lightMode U) (lightMode U)
        (softLeg z (ix P.l))) x := by
  intro U
  have eq : (MWZ.Window.scalar p (-p):ℂ) = -U.k^2 := opposite p
  simp only [direct_eq,eq,measureVertex,coupled,Bool.false_eq_true,↓reduceIte]
  ring

theorem cubic_action (z : ℂ) (f v : Wave) (x : ℝ) :
    let U := external (MWZ.Window.mag p) s hs
    measureVertex (currentAt P p 0 (-p) (lightMode U) (softLeg z (ix P.l))
      (rotateLeg (-P.l) f v)) x = 1/(P.Λ:ℂ) * vertex U z P.c P.l f v x := by
  intro U
  have e : MWZ.Window.scalar p 0 = 0 := by simp [MWZ.Window.scalar]
  have eq : (MWZ.Window.scalar p (-p):ℂ) = -U.k^2 := opposite p
  simp only [current_eq,eq,e,ofReal_zero,vertex,measureVertex,mul_div_assoc]


/-- At unit total hard energy, compare the two placements with the
direct end after restoring the common action coefficient. The identity
is cross-multiplied so a vanishing background is allowed. -/
theorem restored {m : ℝ} (hm : m ≠ 0) (hl : P.l ≠ 0) :
    let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hm
    let J := readValue (directSK (1/2) P.l m)
    let Y := readValue (endpoint V P.c P.l)
    let A := -(coupled P/P.Λ) * J
    let B := coupled P * (1/(P.Λ:ℂ)) * Y
    B+B = A * (-2*I*P.l/Δ m - 2*P.c*(P.l:ℂ)^2/(Δ m*(Δ m+ix P.l))) := by
  intro V J Y A B
  have nz : Δ m+ix P.l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have nd : 3-Δ m-ix P.l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have nj := AppendixA.contact_ne (P.l+m)
  have d : J ≠ 0 := by
    unfold J readValue
    rw [abel_eq (read_direct V P.l).2]
    have e (z t x : ℂ) : Bulk.current z t x = (z+t)*(3-z-t)*x/2 := by
      unfold Bulk.current move
      ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero nz nd) nj) (by norm_num)
  rw [← exchange_eq P.c P.l hl hm,exchange,dite_eq_left hm]
  change B+B = A * (-2*Y / J)
  unfold A B
  field_simp
  ring

end MWZ.Original.Bridge

