module
public import Clock.InitialLimit
/-! The initial boundary term of each signed moment. Strip off the exact
total-energy oscillation and the explicit power of the initial time. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

variable (l p q : ℝ) {r m : ℝ} (V : Vacuum r m)

def upper (a : ℝ) (ha : a < 0) (j : ℕ) (b : ℝ) : ℂ :=
  if hb : b < 0 then initialMoment l p q V.kernel ⟨a,b,ha,hb⟩ j else 0

def endpoint (j : ℕ) (T : ℝ) :=
  edge p q m (-1) j V.v V.dv (-T) * C l r V.u (-T) 0 -
  edge p q m 1 j V.u V.du (-T) * C l r V.v (-T) 0

theorem upper_limit (hm : m ≠ 0) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Tendsto (upper l p q V (-T) (neg_lt_zero.mpr hT) j) future
      (𝓝 (endpoint l p q V j T)) := by
  have a := future_limit l V.free V.posData hm (neg_lt_zero.mpr hT)
  have b := future_limit l V.negative V.negData hm (neg_lt_zero.mpr hT)
  apply ((a.const_mul (edge p q m (-1) j V.v V.dv (-T))).sub
    (b.const_mul (edge p q m 1 j V.u V.du (-T)))).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [upper,dite_eq_left (mem_Iio.mp hy),initialMoment_eq]
  rfl

def envelope (r s : ℝ) (u : Wave) (T : ℝ) :=
  u (-T)/↑(-T:ℝ) * exp (-freq r s * ↑(-T:ℝ))

def amplitude (r m s : ℝ) (j : ℕ) (u du : Wave) (T : ℝ) :=
  extNorm p * extNorm q *
    (envelope r s u T * ((Δ m+j)/T + I*((p:ℂ)+q)*s) + envelope r s du T)

def carrier (r m s : ℝ) (j : ℕ) (T : ℝ) :=
  power (Δ m) (-T) / T * (-(s:ℂ)*T)^j * exp (I*((p:ℂ)+q+r)*s*T)

theorem edge_eq (r m s : ℝ) (j : ℕ) (u du : Wave) {T : ℝ} (hT : 0 < T) :
    edge p q m s j u du (-T) =
      carrier p q r m s j T * amplitude p q r m s j u du T := by
  have hn := ofReal_ne_zero.mpr hT.ne'
  have e : exp (I*((p:ℂ)+q+r)*s*T) * exp (-freq r s * ↑(-T:ℝ)) =
      exp (-I*p*s*↑(-T:ℝ)) * exp (-I*q*s*↑(-T:ℝ)) := by
    rw [← exp_add,← exp_add]
    unfold freq
    push_cast
    congr 1
    ring
  simp only [edge,carrier,amplitude,envelope,plane]
  rw [ofReal_neg] at e ⊢
  generalize exp (I*((p:ℂ)+q+r)*s*T) = K at e ⊢
  generalize exp (-freq r s * -(T:ℂ)) = M at e ⊢
  generalize exp (-I*p*s* -(T:ℂ)) = P at e ⊢
  generalize exp (-I*q*s* -(T:ℂ)) = Q at e ⊢
  field_simp
  linear_combination (power (Δ m) (-T)*(-s*T:ℂ)^j*extNorm p*extNorm q*
    (u (-T)*(Δ m+j+I*((p:ℂ)+q)*s*T)+T*du (-T)))*e

theorem amplitude_limit {r s : ℝ} {u du : Wave} {A : ℂ}
    (a : Tendsto (fun x : ℝ => u x/x * exp (-freq r s*x)) atBot (𝓝 A))
    (b : Tendsto (fun x : ℝ => du x/x * exp (-freq r s*x)) atBot (𝓝 (freq r s*A)))
    (m : ℝ) (j : ℕ) :
    Tendsto (amplitude p q r m s j u du) atTop
      (𝓝 (extNorm p*extNorm q*A*I*((p:ℂ)+q-r)*s)) := by
  have z : Tendsto (fun T : ℝ => (Δ m+j)/T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul (Δ m+j))
  have k := (((a.comp tendsto_neg_atTop_atBot).mul (z.add_const (I*((p:ℂ)+q)*s))).add
    (b.comp tendsto_neg_atTop_atBot)).const_mul (extNorm p*extNorm q)
  rw [show extNorm p*extNorm q*(A*(0+I*((p:ℂ)+q)*s)+freq r s*A) =
      extNorm p*extNorm q*A*I*((p:ℂ)+q-r)*s by unfold freq;ring] at k
  exact k

def leftAmplitude (j : ℕ) (T : ℝ) :=
  amplitude p q r m (-1) j V.v V.dv T * C l r V.u (-T) 0

def rightAmplitude (j : ℕ) (T : ℝ) :=
  amplitude p q r m 1 j V.u V.du T * C l r V.v (-T) 0

theorem endpoint_eq (j : ℕ) {T : ℝ} (hT : 0 < T) :
    endpoint l p q V j T =
      carrier p q r m (-1) j T * leftAmplitude l p q V j T -
      carrier p q r m 1 j T * rightAmplitude l p q V j T := by
  unfold endpoint leftAmplitude rightAmplitude
  have a := edge_eq p q r m (-1) j V.v V.dv hT
  have b := edge_eq p q r m 1 j V.u V.du hT
  rw [ofReal_neg,ofReal_one] at a
  rw [ofReal_one] at b
  rw [a,b,mul_assoc,mul_assoc]

theorem endpoint_limits (j : ℕ) (hm : m ≠ 0) :
    ∃ A B : ℂ, Tendsto (leftAmplitude l p q V j) atTop (𝓝 A) ∧
      Tendsto (rightAmplitude l p q V j) atTop (𝓝 B) := by
  obtain ⟨_,h₁,h₂⟩ := V.negData
  obtain ⟨_,h₃,h₄⟩ := V.posData
  exact ⟨_,_, (amplitude_limit p q h₁ h₂ m j).mul (past_limit l V.free V.posData hm),
    (amplitude_limit p q h₃ h₄ m j).mul (past_limit l V.negative V.negData hm)⟩

end Clock.Bulk.SK.Initial
