module
public import MWZ.LateLimit
public import MWZ.WindowSection
/-! Actual Dyson orders, evaluated on the bounded background. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {p : Model} {k : Mom} {U V W : ℝ}
lemma regA (p : Model) (k : Mom) (q : Bool) (x y : Option Bool) :
    Regular (weightA p k q x y) := by
  intro w a
  exact ((((((ContinuousOn.mul continuousOn_const (insertion_reg p a 0 (.charged q x (k 0) (k 1)))).mul
      (insertion_reg p a 1 (.charged (!q) y (k 2) (k 3)))).mul
      (light_reg a 0 (timeFlag x) (k 0))).mul
      (light_reg a 0 (timeFlag x) (k 1))).mul
      (light_reg a 1 (timeFlag y) (k 2))).mul
      (light_reg a 1 (timeFlag y) (k 3)))

lemma regB (p : Model) (k : Mom) (q : Bool) (x : Option Bool) (y : Bool) (h₃ : 0 < mag (k 3)) :
    Regular (weightB p k q x y) := by
  intro w a
  exact ((((((((ContinuousOn.mul continuousOn_const (insertion_reg p a 0 (.charged q x (k 0) (k 1)))).mul
      (insertion_reg p a 1 (.current))).mul
      (insertion_reg p a 2 (.mixing (!q) y))).mul
      (light_reg a 0 (timeFlag x) (k 0))).mul
      (light_reg a 0 (timeFlag x) (k 1))).mul
      (light_reg a 1 true (k 2))).mul
      (light_reg a 2 y (k 3))).mul
      (hard_reg p a 1 2 h₃))

lemma regC (p : Model) (k : Mom) (q : Bool) (x y : Bool) (h₁ : 0 < mag (k 1)) (h₃ : 0 < mag (k 3)) :
    Regular (weightC p k q x y) := by
  intro w a
  exact (((((((((ContinuousOn.mul (insertion_reg p a 0 (.current)) (insertion_reg p a 1 (.current))).mul
      (insertion_reg p a 2 (.mixing q x))).mul
      (insertion_reg p a 3 (.mixing (!q) y))).mul
      (light_reg a 0 true (k 0))).mul
      (light_reg a 2 x (k 1))).mul
      (light_reg a 1 true (k 2))).mul
      (light_reg a 3 y (k 3))).mul
      (hard_reg p a 0 2 h₁)).mul
      (hard_reg p a 1 3 h₃))

structure Classes (l : 0 < L) (p : Model) (d D s U V W : ℝ) : Prop where
  a : ∀ k, HardBand d D k → mag (k 0+k 1) = s → ∀ q x y,
    ControlledError l p s U A (specA k q x y) (weightA p k q x y) 0 1
  b : ∀ k, HardBand d D k → mag (k 0+k 1) = s → ∀ q x y,
    ControlledError l p s V B (specB k q x y) (weightB p k q x y) 0 1
  c : ∀ k, HardBand d D k → mag (k 0+k 1) = s → ∀ q x y,
    ControlledError l p s W Window.C (specC k q x y false) (weightC p k q x y) 0 1

theorem classes (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) :
    ∃ U V W : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Classes l p d D s U V W := by
  obtain ⟨_,_,_,f,v,h,_,_,_⟩ := from_action p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have bg : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  obtain ⟨U,V,W,hu,hv,hw,ev⟩ := covers p l hd hD
  refine ⟨_,_,_,cost_nonneg L hu 2,cost_nonneg L hv 3,cost_nonneg L hw 4,?_⟩
  filter_upwards [ev,self_mem_nhdsWithin] with s e hs
  have ps := mem_Ioi.mp hs
  constructor
  · intro k band he q x y
    subst s
    apply control l ps (regA p k q x y) (e.a k band q x y)
    intro w
    have eq : rhsA p k q x y = fun a t => weightA p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      rfl
    unfold segment
    rw [← bg,(diagramA h w k q x y ps).equality,eq]
  · intro k band he q x y
    subst s
    have h₃ := hd.trans_le (band 3 (by decide)).1
    apply control l ps (regB p k q x y h₃) (e.b k band q x y)
    intro w
    have eq : rhsB p k q x y = fun a t => weightB p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      unfold rhsB weightB prop; ring
    unfold segment
    rw [← bg,(diagramB h w k q x y ⟨hs,h₃⟩).equality,eq]
  · intro k band he q x y
    subst s
    have h₁ := hd.trans_le (band 1 (by decide)).1
    have h₃ := hd.trans_le (band 3 (by decide)).1
    apply control l ps (regC p k q x y h₁ h₃) (e.c k band q x y)
    intro w
    have eq : rhsC p k q x y false = fun a t => weightC p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      simp only [rhsC,weightC,prop,Bool.false_eq_true,↓reduceIte,add_zero]; ring
    unfold segment
    rw [← bg,(diagramC h w k q x y false ⟨hs,h₁,h₃,by simp⟩).equality,eq]
end MWZ.Window.Late
