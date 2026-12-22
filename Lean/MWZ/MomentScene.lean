module
public import MWZ.MomentNode
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

open MWZ.Window.Split
structure Scene (κ L : ℝ) (w : Cutoffs) (h : ℝ) (k : Mom) : Prop where
  positive : 0<κ
  step : 0<h
  low : κ ≤ mag (k 0)
  high : κ ≤ mag (k 2)
  left : mag (k 1) = mag (k 0)
  right : mag (k 3) = mag (k 2)
  leftCap : mag (k 0)*(-w.b)≤L
  rightCap : mag (k 2)*(-w.b)≤L
  large : κ ≤ h*mag (k 0) ∨ κ ≤ h*mag (k 2)

variable {κ L h θ : ℝ} {w : Cutoffs} {k : Mom}
/-- Two directions for the difference estimates. The common direction
keeps an arbitrary nonnegative right-hand rate in place. -/
abbrev Axis := Option {δ : ℝ // 0≤δ}
def Axis.right : Axis := none
def Axis.common (δ : ℝ) (hδ : 0≤δ) : Axis := some ⟨δ,hδ⟩

def Axis.first : Axis → ℝ → ℝ
  | none, _ => 0
  | some _, x => x
def Axis.extra : Axis → ℝ → ℝ → ℝ
  | none, h, x => x/h
  | some δ, _, _ => δ.val

namespace Scene
variable (a : Scene κ L w h k)
include a
lemma routing {i : Item} (hi : i∈collapsed) : Scene κ L w h (i.reroute k) := by
  have hr := (Window.Late.routes i hi).1
  rcases i with ⟨r,q,b⟩
  simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨a.positive,a.step,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [-mul_neg,Item.reroute,List.getD,a.left,a.right,a.low,a.high,a.leftCap,a.rightCap,a.large,a.large.symm]

lemma rates_ok :
    FitsRate κ (mag (k 0)) (fun x => (rates k 0 (x/h)).1) ∧
    FitsRate κ (mag (k 2)) (fun x => (rates k 0 (x/h)).2) := by
  have N {y : ℝ} (u : κ≤y) : FitsRate κ y (fun _ => 0) :=
    ⟨0,le_rfl,by simpa using a.positive.le.trans u,le_rfl,by simp⟩
  have M {y : ℝ} (u : κ≤h*y) : FitsRate κ y (fun x => x/h) := by
    refine ⟨h⁻¹,inv_nonneg.mpr a.step.le,?_,by simp,by simp [div_eq_mul_inv]⟩
    rw [← div_eq_mul_inv,div_le_iff₀ a.step,mul_comm]; exact u
  have hl := a.left
  have hr := a.right
  simp only [rates,Sample.first,Sample.last,flipAt,hl,hr,decide_eq_true_eq,zero_add]
  by_cases c : mag (k 2)+mag (k 2) < mag (k 0)+mag (k 0)
  · simp only [c,ite_true]
    refine ⟨M (a.large.elim id fun z => z.trans (mul_le_mul_of_nonneg_left (by linarith) a.step.le)), N a.high⟩
  simp only [c,ite_false]
  exact ⟨N a.low,M (a.large.elim (fun z => z.trans (mul_le_mul_of_nonneg_left (by linarith) a.step.le)) id)⟩

lemma selected (j : Axis) :
    FitsRate κ (mag (k 0)) (fun x => (rates k (j.first x) (j.extra h x)).1) ∧
    FitsRate κ (mag (k 2)) (fun x => (rates k (j.first x) (j.extra h x)).2) := by
  cases j with
  | none => exact a.rates_ok
  | some u =>
    obtain ⟨δ,hδ⟩ := u
    constructor
    · refine ⟨1,one_pos.le,by simpa using a.low,?_,?_⟩ <;>
        simp [rates,Axis.first,Axis.extra,Sample.first] <;> split <;> simp [hδ]
    · refine ⟨1,one_pos.le,by simpa using a.high,?_,?_⟩ <;>
        simp [rates,Axis.first,Axis.extra,Sample.last] <;> split <;> simp [hδ]

omit a in
def place {t : ℝ} (at₀ : t≤w.b) (hp : 0<κ) (i j : Vec)
    (m : κ≤mag i) (l : mag j=mag i) (b : mag i*(-w.b)≤L) : Point κ L :=
  ⟨⟨t,w.b,at₀.trans_lt w.hb,w.hb⟩,t,i,j,⟨le_rfl,at₀⟩,hp,m,l,b⟩

end Scene

def volumeBound (w : Cutoffs) := mass w 2 + mass w 3 + mass w 4
lemma volume_nn (w : Cutoffs) : 0 ≤ volumeBound w :=
  add_nonneg (add_nonneg (mass_nn _ _) (mass_nn _ _)) (mass_nn _ _)
def Quote (κ L : ℝ) (n : ℕ) (F : Cutoffs → Mom → ℝ → ℝ → Axis → ℝ → ℂ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ {w k s h d}, ∀ j : Axis, Scene κ L w h k → 0<s → s≤κ/4 → 0≤d →
    ‖diff d (F w k s h j) n 0‖ ≤ volumeBound w * ((2*d)^n*C)

lemma Seed.chain {n : ℕ} {f g : ℝ → ℂ} {D B C : ℝ} (a : Seed n f B) (u : Seed n g C)
    (b : B*C≤D) : Seed n (fun x => f x*g x) D := (a.mul u).weaken b

lemma bound {n m : ℕ} (w : Cutoffs) {F : ℝ → Times m → ℂ}
    (hm : m=2 ∨ m=3 ∨ m=4) {C d : ℝ} (hc : 0≤C) (hd : 0≤d)
    (i : ∀ x, 0≤x → Integrable (F x) (base (Span.past w.b) m))
    (s : ∀ t ∈ Span.region w.b m, Seed n (fun y => F y t) C) :
    ‖diff d (fun y => ∫ t, F y t ∂base (Span.past w.b) m) n 0‖ ≤ volumeBound w * ((2*d)^n*C) := by
  apply (bound_integral w i s hd).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold volumeBound
  rcases hm with rfl|rfl|rfl <;> linarith [mass_nn w 2,mass_nn w 3,mass_nn w 4]

end MWZ.Moment

