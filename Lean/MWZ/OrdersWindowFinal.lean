module
public import MWZ.OrdersWindowTerms
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.ExchangeSurface (planes defect)
open MWZ.Window MWZ.External MWZ.ExchangeBox Clock.Bulk.SK
open MWZ.ExchangeCarrier (speed)
variable {p : Model} {P : Bool → Wave} {r t u s v : ℝ} {K : Mom} {i : Vec}

set_option maxHeartbeats 700000 in
theorem pinched (hp : Physical p P) (ha : p.α≠0) (_hr : 0<r) (_ht : 0<t)
    (hs : 0<s) (hx : s<r+t) (hi : mag i = s) (V : Vacuum s v)
    (eq : V.u = BD.Schlafli.mode s v) (hv : v^2=p.m^2) (a : Bool) :
    Stable (fun w => ∫ x in w.a..w.b,
      Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f (vel (Dyson.leg t a).v) x *
      (pref p * Attach.lineMix p V w a x - rawLimit p i a x)) 0 := by
  let A := -(t:ℂ)^2 * extNorm r * extNorm t * pref p
  have h := polynomial hp ha hs hx V eq hv a v A (A * I * r * Dyson.branchSign a) 0
  apply Stable.congr h.reads
  intro w hw
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le hw] at h
  have y := h.2.trans_lt w.hb
  have n := ofReal_ne_zero.mpr y.ne
  have j : 0<mag i := hi.symm ▸ hs
  have l := (line_limit hp j a y).2
  rw [hi,map_mul,show conj (pref p) = pref p by simp [pref]] at l
  simp only [l,defect,A,Clock.rhs,Dyson.leg,Bulk.external,Bulk.light,vel,plane,planes]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem joint (hp : Physical p P) (ha : p.α≠0) (h : Attach.Shape K r t u)
    (hx : r<t+u) (V : Vacuum r v)
    (eq : V.u = BD.Schlafli.mode r v) (hv : v^2=p.m^2) (a : Bool) :
    Stable (fun c => ∫ x in c.a..c.b, (-1/(x:ℂ))^4 * Attach.pairE p v r t u a x *
      (Attach.lineMix p V c a x - conj (SoftRetarded.rescale r p.l (P (!a)) x))) 0 := by
  let M := -(I * MWZ.sign a * Bulk.quartic (Attach.d p)) *
    Triad.factor p v * extNorm t * extNorm u
  let A := M * Bulk.dot t u r
  let L := I*t*Dyson.branchSign a
  let R := I*u*Dyson.branchSign a
  have g := polynomial hp ha h.pr hx V eq hv a v A (A*(L+R))
    (M*((t:ℂ)^2*(u:ℂ)^2)+A*L*R)
  apply Stable.congr g.reads
  intro w hw
  apply intervalIntegral.integral_congr
  intro x he
  rw [uIcc_of_le hw] at he
  have n := ofReal_ne_zero.mpr (he.2.trans_lt w.hb).ne
  simp only [defect,M,A,L,R,Attach.pairE,Attach.wave,Bulk.cross,InIn.contraction,
    Dyson.leg,Bulk.external,Bulk.light,plane,planes]
  field_simp
  ring

end MWZ.Orders.Windowed

