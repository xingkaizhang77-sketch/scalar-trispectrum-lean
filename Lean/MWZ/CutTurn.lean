module
public import MWZ.CutExact
import all Clock.CommonLate
/-! A switching point inside the window is different from the
turning point of the contour. Track both when integrating by parts. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {i j : Vec} {r m v : ℝ} (hj : 0 < mag j)

def localEdge (q y a : Bool) (v : ℝ) (t : ℝ) : ℂ :=
  let U := Dyson.leg (mag j) a
  boundary w p hj q y a v t +
   if y then srcCoef p q y / 2 * ((-1/(t:ℂ))^3 * Bulk.power (Δ v) t *
     Bulk.power (ix (freq p q)) t * (U.f*U.f) t) else 0

lemma endpoints (q y a : Bool) (v : ℝ) :
    sides w p hj q y a v =
      localEdge w p hj q y a v w.b - localEdge w p hj q y a v w.a := by
  cases y <;> simp only [sides,localEdge,surface,Window.surf,Window.edge,Cutoffs.window,
    ite_true,ite_false,Bool.false_eq_true] <;> ring

def restrictTo (u t : ℝ) (hu : u < 0) (ht : t < 0) : Cutoffs := ⟨u,t,hu,ht⟩

def subIntegral (q y a : Bool) (v : ℝ) (d : Cutoffs) : ℂ :=
  let U := Dyson.leg (mag j) a
  ∫ t in d.a..d.b, lhs (Bulk.power (Δ v)) U.v (hard w p hj q y a).f t

lemma sub_eq (q y a : Bool) (hv : v^2 = p.m^2) (d : Cutoffs) :
    subIntegral w p hj q y a v d =
      pinch (Δ v) (coefficient p q y v * contact d p (mag j) q a v +
        (localEdge w p hj q y a v d.b - localEdge w p hj q y a v d.a)) := by
  have hz : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  let U := Dyson.leg (mag j) a
  let G := otherPower p (hard w p hj q y a) hv
  have h := cut_eq (d.window (freq p q) v) U G hz
  unfold cut at h
  let W := d.window (freq p q) v
  change (∫ t in W.a..W.b, lhs W.S U.v G.f t) = _
  rw [eq_sub_of_add_eq h]
  dsimp only [U]
  rw [local_mass]
  change _ - (d.window _ _).edge (boundary w p hj q y a v) / _ = _
  cases y <;> simp only [pinch,Window.edge,localEdge,surface,Window.surf,Cutoffs.window,
    ite_true,Bool.false_eq_true,ite_false] <;> ring

/- The earlier weights A,B are replaced by a common C after t.
The hard convolution is NOT restarted at the split. -/
set_option maxHeartbeats 600000 in
theorem switching (q y : Bool) (hv : v^2 = p.m^2) (t : ℝ) (ht : t < 0) (A B C : ℂ) :
    let l := restrictTo w.a t w.ha ht
    let r := restrictTo t w.b ht w.hb
    let J := subIntegral w p hj q y
    let F := fun a => localEdge w p hj q y a v
    let P := fun d a => contact d p (mag j) q a v
    A * J true v l - B * J false v l + C * (J true v r - J false v r) =
    pinch (Δ v) (coefficient p q y v *
      (A * P l true - B * P l false + C * (P r true - P r false)) +
      C * (F true w.b - F false w.b) - (A * F true w.a - B * F false w.a) +
      ((A-C)*F true t - (B-C)*F false t)) := by
  dsimp only
  simp only [sub_eq w p hj _ _ _ hv,restrictTo,pinch]
  ring

private theorem source_ok (r : ℝ) (q y a : Bool) :
    CommonLate.Source (source p r q y a) := by
  cases y
  · let Z := srcCoef p q false * I
    have e : source p r q false a = Z • phaseSource (freq p q) r (Dyson.branchSign a)
        (Dyson.branch_sq a) := by
      ext t : 1
      simp only [source,Z,phaseSource,Pi.smul_apply,smul_eq_mul,Dyson.leg,
        Bool.false_eq_true,ite_false]
      ring_nf
      simp [I_sq]
    have g := CommonLate.charge_ok (freq p q) r (Dyson.branchSign a) (Dyson.branch_sq a)
    refine ⟨regular p _ _ _ _,?_,?_⟩
    · obtain ⟨k,hk,f⟩ := g.late
      rw [e]
      refine ⟨‖Z‖*k,by positivity,fun x hx hn => ?_⟩
      rw [Pi.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (f x hx hn) (norm_nonneg _)
    · rw [e]
      exact (g.past.const_mul_left Z).congr
        (fun x => by simp [mul_div_assoc]) (fun _ => rfl)
  · have e : source p r q true a =
        CommonLate.velocitySource (freq p q) r (Dyson.branchSign a) (Dyson.branch_sq a)
          (1-(p.c:ℂ)) (if q then conj p.BG/p.Λ else -(p.BG/p.Λ)) := by
      ext t : 1
      cases q <;> simp [source,srcCoef,Window.charge,freq,CommonLate.velocitySource,
        Dyson.leg,map_ofNat] <;> ring
    rw [e]
    exact CommonLate.velocity_ok _ _ _ _ _ _
end MWZ.Window.Split
