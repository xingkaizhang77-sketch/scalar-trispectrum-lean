module
public import MWZ.CutSource
/-! Fixed external SK index. The two powers solve the same massive
equation. The Green flux and the product-rule surface remain explicit. -/
open Complex MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} {r v : ℝ}

def contact (r : ℝ) (q a : Bool) (v : ℝ) :=
  let U := Dyson.leg r a
  (w.window (freq p q) v).avg (U.f*U.f)

def surface (r : ℝ) (q a : Bool) (v : ℝ) :=
  let U := Dyson.leg r a
  (w.window (freq p q) v).surf (U.f*U.f)

def boundary (hj : 0 < mag j) (q y a : Bool) (v : ℝ) : Wave :=
  let U := Dyson.leg (mag j) a
  let G := hard w p hj q y a
  flux (Δ v) (Bulk.power (Δ v)) U.f U.v G.f G.v

def sides (hj : 0 < mag j) (q y a : Bool) (v : ℝ) :=
  let W := w.window (freq p q) v
  W.edge (boundary w p hj q y a v) +
    if y then srcCoef p q y / 2 * surface w p (mag j) q a v else 0

def coefficient (q y : Bool) (v : ℝ) :=
  if y then srcCoef p q y / 2 * move (Δ v) (ix (freq p q)) 1 else srcCoef p q y

def otherPower {F : Wave} (G : Sol r (Δ p.m) F) (hv : v^2 = p.m^2) :
    Sol r (Δ v) F :=
  { G with
    second := by
      intro x hx
      have h : InIn.potential r (Δ v) x = InIn.potential r (Δ p.m) x := by
        have e : (v:ℂ)^2 = (p.m:ℂ)^2 := by exact_mod_cast hv
        unfold InIn.potential Δ ix
        linear_combination -I^2*e
      rw [h]
      exact G.second x hx }

lemma local_mass (r : ℝ) (q y a : Bool) (v : ℝ) :
    (w.window (freq p q) v).mass ((Dyson.leg r a).f*source p r q y a) =
      coefficient p q y v * contact w p r q a v +
        (if y then srcCoef p q y / 2 * surface w p r q a v else 0) := by
  let W := w.window (freq p q) v
  let U := Dyson.leg r a
  cases y
  · have E : U.f*source p r q false a = srcCoef p q false • (W.P*(U.f*U.f)) := by
      ext x : 1
      simp only [source,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,ite_false,
        W,U,Cutoffs.window]
      ring
    change W.mass (U.f*_) = _
    rw [E,mass_scale,mass_phase,coefficient,ite_eq_right (by decide),ite_eq_right (by decide),add_zero]
    rfl
  · have E : U.f*source p r q true a = (srcCoef p q true/2) • (W.P*vel (dp U U)) := by
      ext x : 1
      simp only [source,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,ite_true,
        W,U,Cutoffs.window,vel,dp,InIn.dprod]
      ring
    have S := ibp W (cdp U U) (Bulk.pair U U rfl).first
    change W.mass (U.f*_) = _
    rw [E,mass_scale,mass_phase,sub_eq_iff_eq_add.mp S,coefficient,ite_eq_left rfl,ite_eq_left rfl]
    change _ = _ * W.avg (U.f*U.f) + _ * W.surf (U.f*U.f)
    unfold move
    ring

theorem fixed_branch (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j)
    (q y a : Bool) (hv : v^2 = p.m^2) :
    pairMoment w p i j q y a v =
      I * MWZ.sign a * multiplier p *
        pinch (Δ v) (coefficient p q y v * contact w p (mag j) q a v +
          sides w p hj q y a v) := by
  have hz : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  let W := w.window (freq p q) v
  let U := Dyson.leg (mag j) a
  let G := otherPower p (hard w p hj q y a) hv
  have h := cut_eq W U G hz
  unfold cut at h
  rw [ordered_line w p hw hj eq]
  congr 1
  change (∫ x in W.a..W.b, lhs W.S U.v G.f x) = _
  rw [eq_sub_of_add_eq h]
  dsimp only [W,U,sides]
  rw [local_mass]
  change _ - (w.window _ _).edge (boundary w p hj q y a v) / _ = _
  unfold pinch
  ring

lemma gluing (hj : 0 < mag j) (q y : Bool) :
    (hard w p hj q y false).f w.b = (hard w p hj q y true).f w.b ∧
    (hard w p hj q y false).v w.b = (hard w p hj q y true).v w.b := by
  have h := glue (w.window 0 p.m) (vacuumAt p hj).kernel _ _
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  exact ⟨h.2.1,h.2.2.2⟩

/-- Exact, including unequal weights. -/
theorem unequal (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j)
    (q y : Bool) (hv : v^2 = p.m^2) (A B : ℂ) :
    A * pairMoment w p i j q y true v + B * pairMoment w p i j q y false v =
      I * multiplier p * pinch (Δ v)
        (coefficient p q y v *
          (A*contact w p (mag j) q true v - B*contact w p (mag j) q false v) +
        B*(sides w p hj q y true v - sides w p hj q y false v) +
        (A-B)*sides w p hj q y true v) := by
  rw [fixed_branch w p hw hj eq _ _ _ hv,fixed_branch w p hw hj eq _ _ _ hv]
  simp only [MWZ.sign,ite_true,Bool.false_eq_true,ite_false,pinch]
  ring
end MWZ.Window.Split
