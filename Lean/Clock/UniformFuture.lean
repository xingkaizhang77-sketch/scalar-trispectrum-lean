module
public import Clock.EnergyRead

/-! Split the surface of the hard energy equation into late and early fluxes. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

def upperTerm {z t : ℂ} {p q r : ℝ} (A : Sample z t p q r) (b : ℝ) :=
  flux z A.w.S (A.V.f*A.W.f) (dp A.V A.W) A.G.f A.G.v b + (p:ℂ)*q*A.concomitant 2 b

variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (x : ℝ) (c : Cutoffs)

def upperSurface := extract l p q L c (fun A => upperTerm (A.atSum x) c.b)
def lowerSurface := extract l p q L c (fun A => upperTerm (A.atSum x) c.a)

lemma split_surface : surface l p q L x c =
    upperSurface l p q L x c - lowerSurface l p q L x c := by
  unfold surface upperSurface lowerSurface
  rw [← map_sub]
  have e (A : Sample (Δ m) (ix l) p q r) :
      2*(A.atSum x).edge + (↑(x-q:ℝ):ℂ)*(q:ℂ)*(A.atSum x).edge₂ =
        upperTerm (A.atSum x) A.w.b - upperTerm (A.atSum x) A.w.a := by
    unfold Sample.edge Sample.edge₂ Window.edge upperTerm
    rw [show (A.atSum x).w.a=A.w.a from rfl,show (A.atSum x).w.b=A.w.b from rfl]
    ring
  change 8*((p:ℂ)*q*r)^2*(_ - _) = 8*((p:ℂ)*q*r)^2*(_ - _)
  simp only [e,Pi.sub_apply]
  rfl
end Clock.Bulk.SK
