module
public import MWZ.ExchangeChargedResult
public import MWZ.ExchangeCarrierVertex
/-! Charged current of graph (b). The two external hard legs yield exactly
five polynomial moments at the moving hard energy. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a b : Bool} {h t u r : ℝ → ℝ} {d D : ℝ}

def inputB (p : Model) (h t u : ℝ → ℝ) (b : Bool) (q : ℝ) := Attach.sourceB p (h q) (t q) (u q) b

theorem localB (p : Model) (a : Bool) (hd : 0<d) (hh : Range h d D)
    (ht : Range t d D) (hu : Range u d D) : Local p a h (inputB p h t u) where
  regular b _ := src_reg p b
  gapInt q _ hx := gap_int p a (hd.trans_le (hh.1 q).1) (hd.trans_le (ht.1 q).1)
    (hd.trans_le (hu.1 q).1) hx
  move := gap_tends p a hd hh ht hu neg_one_lt_zero
  loc q := late_reg p a (hd.trans_le (hh.1 q).1) (hd.trans_le (ht.1 q).1)
    (hd.trans_le (hu.1 q).1)
  bound := by obtain ⟨B,_,w⟩ := late_bound p a hd hh ht hu; exact ⟨B,w⟩
  point _ hx := late_tends p a hd hh ht hu hx.2

private lemma formula (x C B X Y Z T U M V W : ℂ) (hx : x≠0) :
    -C * (x^2 * (B / x^2) * (V*W)) +
    (-C * (X+Y)) * (x^3 * (B / x^2) * (V*W)) +
    (-C * (X*Y) - Z * M * C) * (x^4 * (B / x^2) * (V*W)) +
    (-Z * M * C * (X+Y)) * (x^5 * (B / x^2) * (V*W)) +
    (-Z * C * (X*Y*M + T^2*U^2)) * (x^6 * (B / x^2) * (V*W)) =
    B * (-((1+X*x)*(1+Y*x)*C*V*W) + Z * (-x^2 * (T^2*x*(U^2*x)*C*V*W +
    M*(1+X*x)*(1+Y*x)*C*V*W))) := by
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem sourceB (p : Model) (b : Bool) (dh : Tendsto h pos0 (𝓝 (h 0)))
    (dt : Tendsto t pos0 (𝓝 (t 0))) (pt : 0<t 0)
    (du : Tendsto u pos0 (𝓝 (u 0))) (pu : 0<u 0)
    {W : (ℝ → Wave) → Prop} (g : Stable W (twist b t u)) : W (inputB p h t u b) := by
  have hz : (ix p.l-2).re = -2 := by simp [ix]
  have j {y : ℝ → ℝ} (dy : Tendsto y pos0 (𝓝 (y 0))) :
      Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp dy
  have C := (end_norm dt pt).mul (end_norm du pu)
  have X := ((j dt).const_mul I).mul_const (Dyson.branchSign b)
  have Y := ((j du).const_mul I).mul_const (Dyson.branchSign b)
  let Z := 2 * Attach.d p * Attach.bg p
  have M := ((((j dh).pow 2).sub ((j dt).pow 2)).sub ((j du).pow 2)).div_const 2
  have L := g.basis hz C.neg 2
  have A := g.basis hz (C.neg.mul (X.add Y)) 3
  have B := g.basis hz ((C.neg.mul (X.mul Y)).sub ((M.const_mul Z).mul C)) 4
  have E := g.basis hz (((M.const_mul (-Z)).mul C).mul (X.add Y)) 5
  have F := g.basis hz ((C.const_mul (-Z)).mul (((X.mul Y).mul M).add
    (((j dt).pow 2).mul ((j du).pow 2)))) 6
  apply g.change (g.add (g.add (g.add (g.add L A) B) E) F)
  intro q x hx
  have e : twist b t u q*x = -I*t q*Dyson.branchSign b*x + -I*u q*Dyson.branchSign b*x := by
    simp only [twist,speed,ofReal_add]
    ring
  simp only [pw,ExchangeCarrier.shift _ hx,e,exp_add]
  rw [formula _ _ _ _ _ _ _ _ _ _ _ (ofReal_ne_zero.mpr hx.ne)]
  simp only [inputB,Attach.sourceB,Bulk.cross,contraction,Dyson.leg,Bulk.external,light,plane,Bulk.dot,Z]
  ring

end MWZ.ExchangeCharged
