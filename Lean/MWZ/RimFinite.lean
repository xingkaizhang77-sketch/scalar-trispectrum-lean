module
public import MWZ.RimSegment
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

open MWZ.Window.Split
variable {n : ℕ} {s h e l d D κ a x : ℝ} {w W : Cutoffs} {k : Mom}

def loss (l h x : ℝ) := (16/h^2 * (1/l^31/h^31))*x^((1:ℝ)/8)

lemma plus {C : ℝ} {F : Item → Cutoffs → ℝ → ℂ} (S : List Item)
    (g : ∀ i ∈ S, ‖Moment.diff d (F i w) 2 a - Moment.diff d (F i W) 2 a‖ ≤ C) :
    ‖Moment.diff d (fun y => (S.map (fun i => F i w y)).sum) 2 a -
      Moment.diff d (fun y => (S.map (fun i => F i W y)).sum) 2 a‖ ≤ S.length * C := by
  induction S with
  | nil => simp [Moment.diff_zero]
  | cons i S ih =>
    simp only [List.map_cons,List.sum_cons,Moment.diff_add,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    rw [add_sub_add_comm,add_comm (S.length * C)]
    exact (norm_add_le _ _).trans (add_le_add (g i (by simp)) (ih (fun j m => g j (by simp [m]))))

theorem finite (p : Model) (hk : 0<κ) (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∀ {w W : Cutoffs} {s h e l d a x : ℝ} {k : Mom},
      Slab w W x → 0<h → h≤1 → 0≤a → 0≤d → d≤1 → 0<l → l≤1 → l≤e → 0<s →
      HardBand κ (D/h) k → k 0+k 1+(k 2+k 3)=0 → mag (k 0+k 1)=s →
      ‖Moment.diff d (fun y => Sample.channel p k (mode s p.m) e (y/h) collapsed w) 2 a -
        Moment.diff d (fun y => Sample.channel p k (mode s p.m) e (y/h) collapsed W) 2 a‖ ≤
        C * loss l h x := by
  obtain ⟨A,c,v⟩ := uniform p hk hD
  let Z := max (size 2) (max (size 3) (size 4))
  have z0 : 0≤Z := (size_pos _).trans (le_max_left _ _)
  refine ⟨98*(A*Z),by positivity,?_⟩
  intro w W s h e l d a x k z hh hu ha hd h1 hl hl' he hs band mom eq
  have u {n u v : ℕ} (σ : Fin u ⊕ Fin v ≃ Fin n) (b : Bool) (hu : u≤4) (hv : v≤4)
      {G : Weight n} {i j : Fin n} (r : Regular G) (g : Global p.m s h A G i j) (hn : size n≤Z) :=
    (part σ b hu hv z hh ha hd h1 hl hl' he hs (Action.mu_pos p.principal).ne' r c g).trans
      (show (16/h^2 * (A/l^31/h^31))*x^((1:ℝ)/8)*size n ≤ A*Z*loss l h x from by
        have m := z.pos
        apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
        unfold loss
        exact le_of_eq (by ring))
  unfold Sample.channel
  rw [mul_assoc (98:ℝ),← show (collapsed.length:ℝ)=98 by rw [sizes.1];norm_num]
  apply plus (F:=fun i X y => Sample.graph p (i.reroute k) (mode s p.m) e (y/h) i.q X i.d)
  intro i hi
  have t := (permute (routes i hi).1 band mom eq).1
  have j := v hs hh hu t i.q
  have l := (routes i hi).2
  cases hj : i.d with
  | a X Y =>
    exact u (finSumFinEquiv (m:=1) (n:=1)) (flipAt (i.reroute k)) (by decide) (by decide)
      (regA p _ i.q X Y) (j.1 X Y) (le_max_left _ _)
  | b X Y =>
    exact u (finSumFinEquiv (m:=1) (n:=2)) (flipAt (i.reroute k)) (by decide) (by decide)
      (regB p _ i.q X Y (hk.trans_le (t 3 (by decide)).1)) (j.2.1 X Y)
      ((le_max_left _ _).trans (le_max_right _ _))
  | c X Y both =>
    cases both
    · exact u crossPerm (flipAt (i.reroute k)) (by decide) (by decide)
        (regC p _ i.q X Y (hk.trans_le (t 1 (by decide)).1) (hk.trans_le (t 3 (by decide)).1))
        (j.2.2 X Y) ((le_max_right _ _).trans (le_max_right _ _))
    · simp [hj,allowed] at l
  | _ => simp [hj,allowed] at l

end MWZ.Rim
