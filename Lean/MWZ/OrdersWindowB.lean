module
public import MWZ.OrdersWindowPlacements
/-! The projected fixed-parameter comparisons of Appendix B. Here
all three placements use a common source window before Abel averaging. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r t i v : ℝ} {D : Central.Data}

theorem agreement {F : Field} {L : InIn.Reg} {x : ℂ} (a : Proven F x)
    (b : ∀ e q, F e (diagonal q) = L e q) : Four F (SK.abel L) := by
  obtain ⟨l,t,h⟩ := a.linked
  have z : Tendsto (fun e => limUnder pos0 (L e)) pos0 (𝓝 x) := by
    apply t.congr'
    filter_upwards [h] with e he
    simp_rw [b] at he
    exact he.limUnder_eq.symm
  rw [SK.abel, z.limUnder_eq]
  exact a.four

theorem selected (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : (-v)^2=p.m^2) (k : Triplet K r t i) (hz : K 0+K 1+K 2=0)
    (hs : r+t+i=1) (ar : 2*r<1) (at' : 2*t<1) (ai : 2*i<1) :
    ∃ A, Stable (Selection.hardSum p (f 0) K v r t i) A := by
  have m := exists_path hz
  obtain ⟨⟨_,b⟩,⟨_,c⟩,⟨_,e⟩⟩ := arms h hp ha hv k.R m (by linarith) (by linarith) (by linarith)
  obtain ⟨⟨_,b₁⟩,⟨_,c₁⟩,⟨_,e₁⟩⟩ := arms h hp ha hv k.T m.rotate (by linarith) (by linarith) (by linarith)
  obtain ⟨⟨_,b₂⟩,⟨_,c₂⟩,⟨_,e₂⟩⟩ := arms h hp ha hv k.U m.rotate.rotate (by linarith) (by linarith) (by linarith)
  obtain ⟨_,d⟩ := direct h hp ha hv k hs
  let N := Triangle.norm r t i
  have y := ((d.add (((b.add b₁).add b₂).scale N)).add ((e.add e₁).add e₂)).add
    (((c₁.add c₂).add c).scale N)
  exact ⟨_,y.congr fun w _ => Selection.hard_eq ..⟩

def branchB (D : Central.Data) (p : Model) (K : Mom) (v : ℝ) : Field := fun e w =>
  let n := D.x+D.y+D.z
  softAt (1/(n/D.r)) p.l (-v) (-1) *
    mean (Selection.hardSum p p.BG K v (D.x/n) (D.y/n) (D.z/n)) e w

def fullB (D : Central.Data) (p : Model) (K : Mom) : Field := fun e w =>
  let b := branchB D p K p.m e w + branchB D p K (-p.m) e w
  (singleNorm p.α p.Λ D.x D.y D.z D.r:ℂ) / 2 * (b + conj b)

lemma sync_B (D : Central.Data) (p : Model) (K : Mom) (e q : ℝ) :
    fullB D p K e (diagonal q) = Selection.kernels p p.BG K D.x D.y D.z D.r e q := by
  simp only [fullB,branchB,mean_eq,Selection.kernels,orientations]

theorem all_B (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (bg : f 0=p.BG) (k : Central.route D K) :
    Four (fullB D p K) (Central.B D p K) := by
  obtain ⟨_,_,_,hs⟩ := hard_ratios D.hx D.hy D.hz
  have z (v : ℝ) (hv : (-v)^2=p.m^2) : ∃ A, Proven (branchB D p K v) A := by
    obtain ⟨A,j⟩ := selected h hp ha hv k.1 k.2 hs D.ax D.ay D.az
    rw [bg] at j
    exact ⟨_,j.result.scale _⟩
  obtain ⟨_,a⟩ := z p.m (neg_sq _)
  obtain ⟨_,b⟩ := z (-p.m) (by simp)
  have q := a.add b
  exact agreement ((q.add (Sector.bar q)).scale _) (sync_B D p K)
end MWZ.Orders.Windowed
