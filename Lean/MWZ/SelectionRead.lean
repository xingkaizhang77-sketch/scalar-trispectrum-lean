module
public import MWZ.SelectionProof
public import MWZ.BoxTotal
public import MWZ.LineTotal

/-! Connect the filtered Dyson rows to the actual groups of integrals.
A placement is grouped only after it has passed the cut. Before using
the fixed-charge kernels, re-expand every group and compare *all* its
charge and derivative slots with the selected list. -/
open Clock Clock.Bulk Clock.Bulk.SK Clock.Paper Clock.InIn Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Selection
open MWZ.Window MWZ.Attach
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

abbrev Kind := Fin 7
def Kind.a : Kind := 0
def Kind.b : Kind := 1
def Kind.c : Kind := 2
def Kind.d : Kind := 3
def Kind.e : Kind := 4
def Kind.t : Kind := 5
def Kind.u : Kind := 6

def kind : Pick → Kind
  | .a .. => Kind.a
  | .b .. => Kind.b
  | .c .. => Kind.c
  | .d .. => Kind.d
  | .e .. => Kind.e
  | .t .. => Kind.t
  | .u .. => Kind.u

def places (l : List Item) (tag : Kind) : Places :=
  ((l.filter fun i => decide (kind i.d = tag)).map Item.place).eraseDups

def externalPlaces := places (selected fourth Link.full)
def squeezedPlaces := places (selected third threeLedger)

/-- Every row is accounted for once. In particular, fusing derivative
choices inside a soft-vertex integral does not drop either choice. -/
def Bundles : Prop :=
    attach (externalPlaces Kind.b) Link.picksB ++ attach (externalPlaces Kind.c) (choicesC true) ++
      attach (externalPlaces Kind.d) Link.picksD ++ attach (externalPlaces Kind.e) Link.picksE =
      selected fourth Link.full ∧
    attach (squeezedPlaces Kind.t) picksT ++ attach (squeezedPlaces Kind.u) picksU =
      selected third threeLedger

theorem recombine : Bundles := by
  unfold Bundles externalPlaces squeezedPlaces
  rw [prove.bc.comparison,prove.tu.comparison]
  decide +kernel

/-- Normalize each hard triangle by cycling the leg which is singled
out. In B and E this is slot 2. C singles out mixing slot 1. -/
def cycleBE (p : Labels) := match p.getD 2 2 with
  | 2 => 0
  | 0 => 1
  | _ => 2
def cycleC (p : Labels) := match p.getD 1 1 with
  | 1 => 0
  | 2 => 1
  | _ => 2
def cycleD (_p : Labels) := 2
def order (s : ℕ) : Labels := cyclic.getD s []
def permBE (q : Labels) := (q.take 2).Perm ((order (cycleBE q)).take 2) ∧
    q.drop 2 = (order (cycleBE q)).drop 2
def permC (q : Labels) := (routesC q).Perm (routesC (order (cycleC q)))
def permD (q : Labels) := (q.take 3).Perm ((order (cycleD q)).take 3) ∧
    q.drop 3 = (order (cycleD q)).drop 3

/-- Verify exactly the permitted relabellings in the cyclic integral
representation. For C check the two paths as a multiset. -/
def Routes :=
    (∀ q ∈ externalPlaces Kind.b, permBE q) ∧
    (∀ q ∈ externalPlaces Kind.c, permC q) ∧
    (∀ q ∈ externalPlaces Kind.d, permD q) ∧
    (∀ q ∈ externalPlaces Kind.e, permBE q) ∧
    ((externalPlaces Kind.b).map cycleBE).Perm [0,1,2] ∧
    ((externalPlaces Kind.c).map cycleC).Perm [1,2,0] ∧
    (externalPlaces Kind.d).map cycleD = [2] ∧
    ((externalPlaces Kind.e).map cycleBE).Perm [0,1,2]

theorem routes : Routes := by
  unfold Routes externalPlaces permBE permC permD
  rw [prove.bc.comparison]
  decide +kernel

variable (p : Model) (z : ℂ) (K : Mom) (m r t u : ℝ) (w : Cutoffs)
def turn (K : Mom) : ℕ → Mom
  | 0 => K
  | 1 => cycle K
  | _ => cycle (cycle K)

def evalE : ℕ → ℂ
  | 0 => integralE p z K (-m) r t u w
  | 1 => integralE p z (cycle K) (-m) t u r w
  | _ => integralE p z (cycle (cycle K)) (-m) u r t w

def hardSum :=
  ((externalPlaces Kind.d).map cycleD |>.map
    (fun j => placedD p z (turn K j) (-m) r t u w)).sum +
  Triangle.norm r t u * ((externalPlaces Kind.b).map cycleBE |>.map
    (fun j => integralB p z (turn K j) (-m) w)).sum +
  ((externalPlaces Kind.e).map cycleBE |>.map (evalE p z K m r t u w)).sum +
  Triangle.norm r t u * ((externalPlaces Kind.c).map cycleC |>.map
    (fun j => integralC p z (turn K j) (-m) w)).sum

theorem hard_eq : hardSum p z K m r t u w = Attach.group p z K m r t u w := by
  obtain ⟨_,_,_,_,b,c,d,e⟩ := routes
  rw [hardSum,d,(b.map (fun j => integralB p z (turn K j) (-m) w)).sum_eq,
    (c.map (fun j => integralC p z (turn K j) (-m) w)).sum_eq,(e.map _).sum_eq]
  simp only [Attach.group,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    turn,evalE,add_zero,add_assoc]

def kernels (k₁ k₂ k₃ k₄ : ℝ) : InIn.Reg :=
  let S := k₁+k₂+k₃
  let F := fun j e a => softAt (1/(S/k₄)) p.l (-j) (-1) *
    observation (hardSum p z K j (k₁/S) (k₂/S) (k₃/S)) e a
  orientations (singleNorm p.α p.Λ k₁ k₂ k₃ k₄) fun e a => F p.m e a + F (-p.m) e a

theorem kernels_eq : kernels p z K = Attach.kernels p z K := by
  have eq : hardSum p z K = Attach.group p z K := by
    funext m r t u w; exact hard_eq ..
  unfold kernels
  rw [eq]
  rfl

open MWZ.External MWZ.Spectrum

theorem squeezed_keys : squeezedPlaces Kind.t = [[0,1,2]] ∧ squeezedPlaces Kind.u = [[0,1,2],[1,0,2]] := by
  unfold squeezedPlaces
  rw [prove.tu.comparison]
  decide +kernel

def stagedSum (k : Mom) (e x : ℝ) :=
  ∑ q : Bool,
    (((squeezedPlaces Kind.t).map fun l =>
      ∑ y : Option Bool, staged (rawT p z (assign l k 0) (assign l k 1) (assign l k 2) q y) e x).sum +
    ((squeezedPlaces Kind.u).map fun l =>
      ∑ y : Bool, staged (rawU p z (assign l k 0) (assign l k 1) (assign l k 2) q y) e x).sum)

def cube (i j : Vec) (s : ℝ → Vec) (e x k : ℝ) :=
  (mag (s k):ℂ)^3 * stagedSum p z (External.route i j (s k)) e x

theorem cube_eq : cube p z = External.cube p z := by
  funext i j s e x k
  rw [cube,stagedSum,squeezed_keys.1,squeezed_keys.2,External.cube,External.ledger]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro q _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  rw [Fintype.sum_bool (fun b => ∑ y, orderedTag p z i j (s k) q e x (.inr (b,y)))]
  conv_rhs => rhs; rw [add_comm]
  rfl

def extracted (i j : Vec) (s : ℝ → Vec) (e x k : ℝ) :=
  (cube p z i j s e x k - limUnder pos0 (cube p z i j s e x)) / (↑(k^(3/2:ℝ)):ℂ)

theorem extracted_eq : extracted p z = External.extracted p z := by
  unfold extracted
  rw [cube_eq]
  rfl

end MWZ.Selection
