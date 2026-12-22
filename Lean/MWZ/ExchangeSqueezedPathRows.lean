module
public import MWZ.CentralLarge

/-! At nonzero soft momentum the triangle closes exactly. For equal
hard magnitudes only the spatial charged vertex sees the opening angle.
The identities below compare the Wick entries, before adding the tags. -/
open Complex Filter MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum

def spatial : Tag := .inl (some true)
def correction (R k : ℝ) : ℂ := ↑(k^2 / (2*R^2) : ℝ)
def coeff (R k : ℝ) (a : Tag) : ℂ := if a = spatial then 1 - correction R k else 1

structure Triangle (R k : ℝ) (i j s : Vec) : Prop where
  left : mag i = R
  right : mag j = R
  soft : mag s = k
  total : i + j + s = 0

variable {R k : ℝ} {i j s r : Vec} {p : Model} {P : Bool → Wave}

lemma exact_angle (T : Triangle R k i j s) : scalar i j = -R^2 + k^2/2 := by
  rw [Ray.scalar_product (T.left.trans T.right.symm),T.right,
    eq_neg_of_add_eq_zero_left T.total,mag_flip,T.soft]

lemma direct_ratio (p : Model) (hR : 0<R) (hr : mag r = R) (T : Triangle R k i j s)
    (q : Bool) (z : Option Bool) (a : Signs 1) (y : Times 1) :
    Split.direct p i j q z a y = coeff R k (.inl z) * Split.direct p (-r) r q z a y := by
  have e : scalar (-r) r = -R^2 := by rw [← hr,mag_square]; simp [scalar,Finset.sum_neg_distrib]
  have v : (R:ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  rcases z with _|(_|_) <;>
    simp [Split.direct,Window.external,ins,Window.factor,timeFlag,fac,T.left,T.right,mag_flip,hr,coeff,
      spatial,e,exact_angle T,correction]
  field_simp
  ring

lemma mixed_same (p : Model) {x y u v : Vec} (a : mag x = mag u) (b : mag y = mag v)
    (q z : Bool) : Split.mixed p x y q z = Split.mixed p u v q z := by
  funext x y
  simp only [Split.mixed,Window.external,Window.prop,a,b]

lemma arm_scale {n : ℕ} (G H : Weight n) (c : ℂ) (τ : Fin n) (e x : ℝ)
    (h : ∀ a y, G a y = c * H a y) :
    External.arm p P G τ e x k = c * External.arm p P H τ e x k := by
  simp only [External.arm,Finset.mul_sum,Spectrum.full,← integral_const_mul]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun y => ?_)
  simp only [Spectrum.weighted,h]
  ring

lemma base_scale {n : ℕ} (G H : Weight n) (c : ℂ) (τ : Fin n) (e x : ℝ)
    (h : ∀ a y, G a y = c * H a y) :
    pedestal p G τ e x = c * pedestal p H τ e x := by
  simp only [pedestal,Finset.mul_sum,Spectrum.full,← integral_const_mul]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae (.of_forall fun y => ?_)
  simp only [Spectrum.weighted,h]
  ring

lemma both_scale (p : Model) (P : Bool → Wave) (hR : 0<R) (hr : mag r = R)
    (T : Triangle R k i j s) (e x : ℝ) (z : Tag) :
    measuredTag p P i j e x k z = coeff R k z * measuredTag p P (-r) r e x k z ∧
    constantTag p i j e x z = coeff R k z * constantTag p (-r) r e x z := by
  have a : mag i = mag (-r) := by rw [T.left,mag_flip,hr]
  have b := T.right.trans hr.symm
  rcases z with z|⟨_|_,d⟩
  · exact ⟨arm_scale _ _ _ _ _ _ (direct_ratio p hR hr T true z),
      base_scale _ _ _ _ _ _ (direct_ratio p hR hr T true z)⟩
  · simp [measuredTag,constantTag,coeff,spatial,mixed_same p a b]
  · simp [measuredTag,constantTag,coeff,spatial,mixed_same p b a]

variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u) (hp : Physical p P)
  (hR : 0<R) (hr : mag r = R) {e x : ℝ} (he : 0<e) (hx : 0<x)
include h hp hR hr he hx

theorem row (T : Triangle R k i j s) (hk : 0<k) (q : Bool) (z : Tag) :
    orderedTag p (f 0) i j s q e x z =
      coeff R k z * orderedTag p (f 0) (-r) r s q e x z := by
  have hs := hk.trans_eq T.soft.symm
  obtain ⟨v,w⟩ := layout h hp (hR.trans_eq T.left.symm) (hR.trans_eq T.right.symm) hs he hx z
  obtain ⟨a,b⟩ := layout h hp (hR.trans_eq (by rw [mag_flip,hr] : R = mag (-r)))
    (hR.trans_eq hr.symm) hs he hx z
  obtain ⟨m,c⟩ := both_scale p P hR hr T e x z
  have t : orderedTag p (f 0) i j s true e x z =
      coeff R k z * orderedTag p (f 0) (-r) r s true e x z := by
    rw [v,a,T.soft,m,c]
    ring
  cases q
  · rw [w,b,t,map_mul]
    by_cases hz : z = spatial <;> simp only [coeff,hz,ite_true,ite_false,correction,map_one,map_sub,conj_ofReal]
  · exact t

def column (p : Model) (B : ℂ) (r s : Vec) (e x : ℝ) :=
  (mag s:ℂ)^3 * ∑ q : Bool, orderedTag p B (-r) r s q e x spatial

theorem ledger_eq (T : Triangle R k i j s) (hk : 0<k) :
    External.ledger p (f 0) i j s e x =
      External.ledger p (f 0) (-r) r s e x - correction R k * column p (f 0) r s e x := by
  have z (q : Bool) : (∑ a, orderedTag p (f 0) i j s q e x a) =
      (∑ a, orderedTag p (f 0) (-r) r s q e x a) -
        correction R k * orderedTag p (f 0) (-r) r s q e x spatial := by
    have d : (∑ a, (orderedTag p (f 0) (-r) r s q e x a - orderedTag p (f 0) i j s q e x a)) =
        correction R k * orderedTag p (f 0) (-r) r s q e x spatial := by
      rw [Finset.sum_eq_single_of_mem spatial (Finset.mem_univ _),row h hp hR hr he hx T hk]
      · rw [coeff,ite_eq_left rfl]
        ring
      · intro a _ ne
        rw [row h hp hR hr he hx T hk,coeff,ite_eq_right ne,one_mul,sub_self]
    rw [Finset.sum_sub_distrib] at d
    rw [← d]
    abel
  simp only [External.ledger,z,Finset.sum_sub_distrib,← Finset.mul_sum,column]
  ring

end MWZ.ExchangeSqueezed
