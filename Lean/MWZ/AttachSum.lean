module
public import MWZ.AttachCIntegral
/-! Combine the placements using the same triangle for every class.
The three assignments for C label the inner mixing leg, not the outer leg. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External

def cycle (K : Mom) : Mom := fun n => if n=0 then K 1 else if n=1 then K 2 else K 0
structure Triplet (K : Mom) (r t u : ℝ) : Prop where
  R : Shape K r t u
  T : Shape (cycle K) t u r
  U : Shape (cycle (cycle K)) u r t

def placedD (p : Model) (B₀ : ℂ) (K : Mom) (v r t u : ℝ) (c : Cutoffs) :=
  Triangle.norm r t u *
    (∫ x in c.a..c.b, (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) *
      (directTerm p B₀ K v false x + directTerm p B₀ K v true x))

lemma direct_eq {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {r t u v : ℝ}
    (h : EOM p g pot f u₀) {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (k : Triplet K r t u) (c : Cutoffs) :
    placedD p (f 0) (cycle (cycle K)) v r t u c = integralD p (f 0) v r t u c := by
  have eq : ∀ b x, HD p (cycle (cycle K)) true ![b] ![x] = HD p (along r t u) true ![b] ![x] := by
    intro b x
    simp [HD,Window.external,cycle,along,k.R.R,k.R.T,k.R.U,Triad.radial k.R.pr,
      Triad.radial k.R.pt,Triad.radial k.R.pu]
  unfold placedD integralD
  apply congrArg (fun z : ℂ => Triangle.norm r t u * z)
  apply intervalIntegral.integral_congr
  intro x hx
  have l : x<0 := InIn.negInterval c.ha c.hb hx
  have z (J : Mom) (b : Bool) : directTerm p (f 0) J v b x =
      HD p J true ![b] ![x] * wave p v x :=
    (readD h hp ha hv J ![b] ![x] l).limUnder_eq
  simp only [z,eq]

def group (p : Model) (B₀ : ℂ) (K : Mom) (m r t u : ℝ) (c : Cutoffs) : ℂ :=
  placedD p B₀ (cycle (cycle K)) (-m) r t u c +
    Triangle.norm r t u*(integralB p B₀ K (-m) c + integralB p B₀ (cycle K) (-m) c +
      integralB p B₀ (cycle (cycle K)) (-m) c) +
    (integralE p B₀ K (-m) r t u c + integralE p B₀ (cycle K) (-m) t u r c +
      integralE p B₀ (cycle (cycle K)) (-m) u r t c) +
    Triangle.norm r t u*(integralC p B₀ (cycle K) (-m) c +
      integralC p B₀ (cycle (cycle K)) (-m) c + integralC p B₀ K (-m) c)

variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u m : ℝ} {c : Cutoffs}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : (-m)^2=p.m^2)
    (k : Triplet K r t u)
include h hp ha hv k

lemma group_eq (hc : c.a ≤ c.b)
    (D : Vacuum r (-m)) (dr : D.u = BD.Schlafli.mode r (-m))
    (E : Vacuum t (-m)) (et : E.u = BD.Schlafli.mode t (-m))
    (F : Vacuum u (-m)) (fu : F.u = BD.Schlafli.mode u (-m)) :
    group p (f 0) K m r t u c = Triad.factor p (-m) *
      Bulk.sum (Triangle.fullGraphs (d p) (bg p) D E F p.l c) := by
  have v : m^2=p.m^2 := by simpa using hv
  rw [group,direct_eq h hp ha hv k c,integrated h hp ha hv k.R.pr k.R.pt k.R.pu D hc,
    integratedB h hp ha v k.R D dr hc,integratedB h hp ha v k.T E et hc,
    integratedB h hp ha v k.U F fu hc,
    integratedE h hp ha v k.R D dr hc,integratedE h hp ha v k.T E et hc,
    integratedE h hp ha v k.U F fu hc,
    integratedC h hp ha v k.T D dr hc E et F fu,integratedC h hp ha v k.U E et hc F fu D dr,
    integratedC h hp ha v k.R F fu hc D dr E et]
  simp only [Triangle.fullGraphs,Bulk.sum]
  ring

theorem sum_eq (hc : c.a ≤ c.b) (hj : m ≠ 0) :
    group p (f 0) K m r t u c = Triad.factor p (-m) *
      Bulk.sum (AppendixB.graphs p.α p.c p.l p.m m r t u c) := by
  rw [AppendixB.graphs,dite_eq_left ⟨k.R.pr,k.R.pt,k.R.pu,hj⟩]
  exact group_eq h hp ha hv k hc (BD.Schlafli.vacuum k.R.pr (neg_ne_zero.mpr hj)) rfl
    (BD.Schlafli.vacuum k.R.pt (neg_ne_zero.mpr hj)) rfl
    (BD.Schlafli.vacuum k.R.pu (neg_ne_zero.mpr hj)) rfl

theorem result (hj : m ≠ 0) (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Reads (group p (f 0) K m r t u) (AppendixB.coef p.c p.l p.m m r t u) := by
  apply reads_window (Triad.result hp ha hj hv k.R.pr k.R.pt k.R.pu hs ar at' au)
  intro w hw
  rw [sum_eq h hp ha hv k hw hj,Triad.sum_eq hp ha hv hw k.R.pr k.R.pt k.R.pu hj]
end MWZ.Attach
