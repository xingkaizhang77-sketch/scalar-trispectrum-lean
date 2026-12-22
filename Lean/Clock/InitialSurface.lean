module
public import Clock.InitialMode
public import Clock.UniformFutureTerm
/-! Initial surface of the energy equation. The two concomitants combine
into a single light leg at the total external energy x. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def single (m x s : ℝ) (u du : Wave) (T : ℝ) :=
  (T:ℂ)^(Δ m) * exp (I*x*s*T) *
    (((x:ℂ)^2 - (Δ m-1)*I*s*x/T + (Δ m-1)/(T:ℂ)^2)*H u T +
      (1/(T:ℂ)-I*s*x)*J u du T)

variable (l p q : ℝ) {r m : ℝ} (V : Vacuum r m)

def lower (x T b : ℝ) :=
  (8*((p:ℂ)*q*r)^2 * extNorm p * extNorm q) *
    (single m x 1 V.u V.du T * C l r V.v (-T) b -
      single m x (-1) V.v V.dv T * C l r V.u (-T) b)

lemma flux_eq (x s : ℝ) (hs : (s:ℂ)^2=1) (u du f df : Wave) (N W : ℂ)
    {t : ℝ} (ht : t < 0) (h : f t = u t * W) (d : df t = du t * W) :
    flux (Δ m) (power (Δ m)) (light x s N hs).f (light x s N hs).v f df t =
      N * single m x s u du (-t) * W := by
  have hn := ofReal_ne_zero.mpr ht.ne
  simp only [flux,light,plane,h,d,single,H,J,power,neg_neg,ofReal_neg]
  rw [show I*x*s*(-(t:ℂ)) = -I*x*s*t by ring]
  generalize exp (-I*x*s*t) = P
  field_simp
  ring

theorem lower_eq (x : ℝ) (c : Cutoffs) :
    lowerSurface l p q V.kernel x c = lower l p q V x (-c.a) c.b := by
  let A := plus l p q V.kernel c
  let B := minus l p q V.kernel c
  obtain ⟨a,b⟩ := plus_data l p q V.kernel c
  obtain ⟨d,e⟩ := minus_data l p q V.kernel c
  have α := flux_eq (m := m) x (-1) (by norm_num) V.v V.dv A.G.f A.G.v
    (extNorm p * extNorm q) _ c.ha a b
  have β := flux_eq (m := m) x 1 (by norm_num) V.u V.du B.G.f B.G.v
    (extNorm p * extNorm q) _ c.ha d e
  change 8*((p:ℂ)*q*r)^2 * (upperTerm (B.atSum x) c.a - upperTerm (A.atSum x) c.a) = _
  rw [term_eq B x _ c.ha,term_eq A x _ c.ha]
  simp only [ofReal_neg,ofReal_one] at α β
  erw [α,β]
  simp only [lower,neg_neg,Vacuum.kernel]
  ring

end Clock.Bulk.SK.Initial
