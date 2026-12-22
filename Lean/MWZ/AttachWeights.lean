module
public import MWZ.AttachClip
/-! Vertex factors derived for an arbitrary hard triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
structure Shape (K : Mom) (r t u : ℝ) : Prop where
  R : mag (K 2)=r
  T : mag (K 0)=t
  U : mag (K 1)=u
  S : mag (K 0 + K 1)=r
  pr : 0<r
  pt : 0<t
  pu : 0<u
variable {K : Mom} {r t u v x : ℝ} (k : Shape K r t u)

lemma dot_eq : ∀ (i j : Vec), (scalar i j:ℂ) = Bulk.dot (mag i) (mag j) (mag (i+j)) := by
  intro i j
  have a : scalar (i+j) (i+j) = scalar i i + scalar j j + 2*scalar i j := by
    simp only [scalar,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Bulk.dot,← ofReal_pow,mag_square,a,ofReal_add,ofReal_mul,ofReal_ofNat]
  ring

def d (p : Model) : ℂ := ↑(1-p.c:ℝ)
def bg (p : Model) : ℂ := conj p.BG/p.α
def norm (p : Model) : ℂ := (p.Λ:ℂ)^3/p.α
def current (p : Model) (r : ℝ) (a : Bool) (x : ℝ) :=
  I * MWZ.sign a * Bulk.cubic (d p) p.l * vel (Dyson.leg r a).v x
def sourceB (p : Model) (r t u : ℝ) (b : Bool) :=
  fun y => Bulk.power (ix p.l) y *
    (-((Dyson.leg t b).f y * (Dyson.leg u b).f y) +
    2 * d p * bg p * cross (Dyson.leg t b) (Dyson.leg u b) (Bulk.dot t u r) y)

lemma current_weight (p : Model) (i : Vec) (hi : mag i = r) (hr : 0<r) (a : Bool) (hx : x<0) :
    ins p .current a x * Window.external i true a x = current p r a x / p.Λ := by
  rw [slope i (hi.symm ▸ hr) _ hx,hi]
  simp only [ins,Window.factor,current,Bulk.cubic,vel,d,ofReal_sub,ofReal_one]
  ring

include k
lemma plus_mom : 0<mag (K 0+K 1) := k.S.symm ▸ k.pr
lemma single_mom : 0<mag (K 2) := k.R.symm ▸ k.pr
lemma derivative (s : Bool) (b : Bool) (hx : x<0) :
    fac s (K 0) (K 1) x *
      Window.external (K 0) (!s) b x * Window.external (K 1) (!s) b x =
    if s then -(x:ℂ)^2 * Bulk.dot t u r * (Dyson.leg t b).f x * (Dyson.leg u b).f x
    else -(x:ℂ)^2 * (Dyson.leg t b).v x * (Dyson.leg u b).v x := by
  have hi : 0<mag (K 0) := by rw [k.T];exact k.pt
  have hj : 0<mag (K 1) := by rw [k.U];exact k.pu
  cases s <;> simp only [fac,light _ hi,light _ hj,slope _ hi b hx,slope _ hj b hx,
    dot_eq,k.T,k.U,k.S,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,mul_one]

def three (f : Option Bool → ℂ) := f none + f (some false) + f (some true)

lemma charged (p : Model) (ha : p.α ≠ 0) (b : Bool) (hx : x<0) :
    three (fun z => Window.Split.direct p (K 0) (K 1) true z ![b] ![x]) =
    (p.α/(p.Λ:ℂ)^2) * (MWZ.sign b * (I * sourceB p r t u b x)) := by
  have hi : 0<mag (K 0) := by rw [k.T];exact k.pt
  have hj : 0<mag (K 1) := by rw [k.U];exact k.pu
  have hn := ofReal_ne_zero.mpr ha
  have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp [three,Window.Split.direct,ins,Window.factor,Window.charge,fac,timeFlag,sourceB,Bulk.cross,
    InIn.contraction,d,bg,light _ hi,light _ hj,slope _ hi b hx,slope _ hj b hx,
    dot_eq,k.T,k.U,k.S,Link.phase_eq _ _ hx]
  field_simp
  ring
end MWZ.Attach
