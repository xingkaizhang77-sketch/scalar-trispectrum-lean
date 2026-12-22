module
public import MWZ.ExchangeChargedJoin
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox MWZ.ExchangePinch Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom}

def currentB (p : Model) (X : ℝ → Mom) (q e : ℝ) :=
  Attach.norm p * integral p X none q e
def currentC (p : Model) (X : ℝ → Mom) (q e : ℝ) :=
  Attach.norm p * integral p X (some true) q e + Attach.norm p * integral p X (some false) q e

def Aligned (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) (r t v : ℝ) : Prop :=
  Ordered p B K X r t v ∧
  (∃ A, Terminal (currentB p X) v A ∧ SK.Reads (Attach.integralB p B K v) A) ∧
  (∃ A, Terminal (currentC p X) v A ∧ SK.Reads (Attach.integralC p B K v) A)

theorem align (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (x : PhysicalPath X K) (hr : r<t+i) (ht : t<r+i)
    (hv : (-v)^2=p.m^2) (V : Vacuum i (-v)) (e : V.u = BD.Schlafli.mode i (-v))
    (b : ReferenceValue p false r t (K 1) (-v))
    (l : ReferenceValue p true r t (K 1) (-v)) (cl : Change p r t (K 1) V)
    (j : ReferenceValue p true t r (K 1) (-v)) (cr : Change p t r (K 1) V) :
    Aligned p (f 0) K X r t (-v) := by
  have z := ordered h hp ha sh x hr ht hv
  refine ⟨z,⟨_,z.b.terminal.scale _,referenceB h hp ha sh hv b⟩,
    ⟨_,(z.left.terminal.scale (Attach.norm p)).add (z.right.terminal.scale (Attach.norm p)),?_⟩⟩
  have n := Attach.nz hv
  have y : v^2=p.m^2 := by simpa using hv
  let L := BD.Schlafli.vacuum sh.pr n
  let R := BD.Schlafli.vacuum sh.pt n
  have k := joined hp ha hv sh.pr sh.pt (hard1 sh) V L l cl
  have m := joined hp ha hv sh.pt sh.pr (hard1 sh) V R j cr
  apply reads_window (k.add m)
  intro w hw
  rw [Attach.integralC,Attach.partialC h hp ha y sh V e hw false L rfl,
    Attach.partialC h hp ha y sh V e hw true R rfl]
  rfl

end MWZ.ExchangeCharged
