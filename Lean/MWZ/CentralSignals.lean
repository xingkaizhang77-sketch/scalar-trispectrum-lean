module
public import MWZ.CentralComponents
public import MWZ.BoxTotal
public import MWZ.LineTotal
public import MWZ.WindowSection
public import MWZ.SelectionRead
public import Clock.ExternalLimit
/-! At finite parameters use the same model, bounded background and physical
external modes. Each readout is defined by integrals alone. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Spectrum

structure Data where
  k : ℝ
  t : ℝ
  s : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  r : ℝ
  hk : 0 < k
  ht : 0 < t
  hs : 0 < s
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hr : 0 < r
  ax : 2*(x/(x+y+z)) < 1
  ay : 2*(y/(x+y+z)) < 1
  az : 2*(z/(x+y+z)) < 1

variable (D : Data) (p : Model)
def route (K : Mom) :=
  let S := D.x+D.y+D.z
  Attach.Triplet K (D.x/S) (D.y/S) (D.z/S) ∧ K 0+K 1+K 2=0

theorem geometry : ∃ K, route D K := by
  obtain ⟨a,b,c,d⟩ := hard_ratios D.hx D.hy D.hz
  exact Attach.realize a b c d D.ax D.ay D.az

def shape := Probe.Geometry.quad D.k D.t 0
def A (n : ℕ) := wave p n (shape D) D.s
def B (K : Mom) := SK.abel (Selection.kernels p p.BG K D.x D.y D.z D.r)
def C (s : ℝ) := SK.abel (AppendixC.kernels .total p.α p.Λ p.c p.l p.m D.k D.k s)

def EqA := TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t D.s
def EqB := TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z D.r
def EqC (s : ℝ) := TeX.squeezedFinite p.α p.Λ p.c p.l p.m D.k D.k s

def Placed (K : Mom) (n : ℕ) : Prop :=
  A D p n = (EqA D p : ℂ) ∧ B D p K = (EqB D p : ℂ) ∧
    ∀ s : ℝ, 0<s → C D p s = (EqC D p s : ℂ)

def CentralFamily : Prop :=
  ∃ Y, Probe.Family Y (Probe.Geometry.quad D.k D.t) (min D.k D.t) (min D.k D.t) (max D.k D.t) ∧
  ∀ n, FromTree p (shape D) n D.s Y (A D p n) ∧
    Evaluates (fun e r => treeFP p (shape D) n D.s e r - joint p n (shape D) D.s e r) 0 ∧
    (∀ m, A D p m = A D p n) ∧
    (∀ P : Vec, mag P = 1/2 → Evaluates (Original.Bridge.signalIntegral p P D.k D.k D.t D.t D.s)
      (A D p n))

def ExternalFamily : Prop :=
  ∀ (i j : Vec), mag i = D.k → mag j = D.k → i+j=0 →
  ∀ s : ℝ → Vec, (∀ k, 0<k → mag (s k) = k) →
    (∀ e x : ℝ, 0<e → 0<x → Tendsto (Selection.cube p p.BG i j s e x) pos0
      (𝓝 (External.baseline p i j e x))) ∧
    Tendsto (fun t => Selection.extracted p p.BG i j s t.1.1 t.1.2 t.2 -
      ↑(t.2^(3/2:ℝ)) * C D p t.2) External.sequential (𝓝 0)

structure Verified (g : Action.Grad) (pot : Wave) : Prop where
  background : ∃ f v : Wave, EOM p g pot f v ∧ f 0 = p.BG ∧
    (∀ t, Action.VertexExpansion p.α p.Λ p.M2 p.c p.l (metric t) f)
  inputs : Families ∧ VacuumLines p ∧ GradientPair ∧ Reconstructs p p.BG
  selection : Selection.Proven
  splitLedger : Selection.Split p p.BG
  groups : Selection.Bundles ∧ Selection.Routes
  time : ∀ (w : Cutoffs) (k : Mom),
    Selection.Readout (Selection.selected Selection.pair Link.ledger) collapsed w p p.BG k ∧
    Selection.Readout (Selection.selected Selection.fourth Link.full) Window.single w p p.BG k ∧
    Selection.Readout (Selection.selected Selection.third Selection.threeLedger)
      Window.squeezed w p p.BG k
  exchange : CentralFamily D p
  branches : ∀ j, Components p (shape D) j D.s
  attach : Boxes.allWindows p p.BG ∧ Attach.inventory ∧ Attach.reversals p p.BG
  triangle : ∃ K, route D K
  four : ∀ K, route D K → Evaluates (Selection.kernels p p.BG K D.x D.y D.z D.r) (B D p K)
  line : ExternalFamily D p
  three : ∀ s, 0<s → Evaluates (AppendixC.kernels .total p.α p.Λ p.c p.l p.m D.k D.k s) (C D p s)
  finite : ∀ K, route D K → ∀ n, Placed D p K n

theorem verify (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l) :
    Verified D p g pot := by
  obtain ⟨a,b,c,f,v,h,hv,y,z⟩ := Window.from_action p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have bg : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  rw [bg] at y z
  obtain ⟨Y,H,w⟩ := physical_scales p g pot hg ha hl D.hk D.ht
  have b4 (K : Mom) (k : route D K) :
      Evaluates (Selection.kernels p p.BG K D.x D.y D.z D.r) (EqB D p) := by
    rw [Selection.kernels_eq,← bg]
    exact Attach.finite h k.1 ha hl D.hx D.hy D.hz D.hr D.ax D.ay D.az
  have c3 (s : ℝ) (hs : 0<s) :
      Evaluates (AppendixC.kernels .total p.α p.Λ p.c p.l p.m D.k D.k s) (EqC D p s) :=
    FiniteMatch.squeezed ha p.scale_pos hl (Action.mu_pos p.principal) D.hk D.hk hs
  have selected := Selection.prove
  refine ⟨⟨f,v,h,bg,hv⟩,⟨a,b,c,y⟩,selected,?_,⟨Selection.recombine,Selection.routes⟩,?_,
    ⟨Y,H,?_⟩,?_,?_,geometry D,?_,?_,?_,?_⟩
  · rw [← bg]
    exact Selection.channels h
  · intro w k
    exact ⟨Selection.compare selected.ab (z w k).1,
      Selection.compare selected.bc (z w k).2.1,Selection.compare selected.tu (z w k).2.2⟩
  · intro n
    obtain ⟨i,j,k,l,_⟩ := w n D.s D.hs
    exact ⟨i,j,k,l⟩
  · intro j
    exact components p (shape D) j D.s (sorted H).1 ha hl (w j D.s D.hs).1.2.2.2
  · rw [← bg]
    exact ⟨Boxes.windows h hl ha,Attach.counts,Attach.charges h⟩
  · intro K k
    rw [B,SK.abel_eq (b4 K k)]
    exact b4 K k
  · intro i j hi hj hz s hs
    have r := External.paper p g pot hl ha (D.hk.trans_eq hi.symm) (D.hk.trans_eq hj.symm)
      (hi.trans hj.symm) hz hs f v h
    rw [bg,hj,← Selection.cube_eq,← Selection.extracted_eq] at r
    refine ⟨r.1,r.2.congr' ?_⟩
    rw [EventuallyEq,eventually_curry_iff,eventually_curry_iff]
    filter_upwards with e
    filter_upwards with x
    filter_upwards [self_mem_nhdsWithin] with k hk
    simp only [C,SK.abel_eq (c3 k hk),EqC,ofReal_mul]
  · intro s hs
    rw [C,SK.abel_eq (c3 s hs)]
    exact c3 s hs
  · intro K k n
    exact ⟨(w n D.s D.hs).2.2.2.2,SK.abel_eq (b4 K k),fun _ hs => SK.abel_eq (c3 _ hs)⟩

end MWZ.Central
