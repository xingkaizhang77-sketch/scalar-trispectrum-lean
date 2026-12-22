module
public import MWZ.CentralSeries
/-! All monomials of both SK branches. The angular integration is
already done in the coefficients. No small-ratio approximation. -/
open Complex Set MeasureTheory Filter Clock Clock.InIn Clock.InIn.Ordered
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central.Series
variable (P : End) (n : ℕ) (a b : ℝ) {h : ℝ}

def block (z : ℂ) (i j d : ℕ) :=
  mulCoeff P z i j * Ordered.scale n j (n+4-i) z *
    coef P.w n (n+j+1) (n+4-i) 0 d

def chart (z : ℂ) (i j : ℕ) (h : ℝ) (d : ℕ) :=
  mulCoeff P z i j * (h:ℂ)^(n+5) * Ordered.scale n j (n+4-i) z *
    (coef P.w n (n+j+1) (n+4-i) 1 d *
    (↑(h/(1+h):ℝ):ℂ)^d / (↑(1+h:ℝ):ℂ)^(n+j+2))

def combine (f : ℂ → ℕ → ℕ → ℕ → ℂ) (d : ℕ) :=
  ((b:ℂ)-a) * ((∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, f (tilt (-I) 0) i j d) -
    (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, f (tilt I 0) i j d))

theorem strict (hh : 0 ≤ h) (hs : h < 1) :
    HasSum (fun d => combine a b (block P n) d * (h:ℂ)^(n+5+d))
      (Ordered.result P n a b 0 h) := by
  have m (z : ℂ) (i j : ℕ) :
      HasSum (fun d => block P n z i j d * (h:ℂ)^(n+5+d))
        (mulCoeff P z i j * piece P.w n j (n+4-i) z h) := by
    convert (open_interval P.w n (n+j+1) (n+4-i) hh hs).mul_left
      (mulCoeff P z i j * ((h:ℂ)^(n+5) * Ordered.scale n j (n+4-i) z)) using 1
    · funext d
      rw [block,pow_add]
      ring
    · unfold piece
      ring
  have r (z : ℂ) :
      HasSum (fun d => ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        block P n z i j d * (h:ℂ)^(n+5+d)) (Ordered.value P n z h) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => m z i j
  simpa only [combine,Ordered.result,mul_assoc,sub_mul,Finset.sum_mul] using
    ((r (tilt (-I) 0)).sub (r (tilt I 0))).mul_left ((b:ℂ)-a)

theorem inclusive (hh : 0 ≤ h) :
    HasSum (combine a b (fun z i j => chart P n z i j h))
      (Ordered.result P n a b 0 h) := by
  have m (z : ℂ) (i j : ℕ) :
      HasSum (chart P n z i j h)
        (mulCoeff P z i j * piece P.w n j (n+4-i) z h) := by
    convert (closed_interval P.w n (n+j+1) (n+4-i) hh).mul_left
      (mulCoeff P z i j * (h:ℂ)^(n+5) * Ordered.scale n j (n+4-i) z) using 1
    · rfl
    unfold piece
    ring
  have r (z : ℂ) :
      HasSum (fun d => ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        chart P n z i j h d) (Ordered.value P n z h) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => m z i j
  exact ((r (tilt (-I) 0)).sub (r (tilt I 0))).mul_left ((b:ℂ)-a)

def Regular (h : ℝ) : Prop :=
  ∃ z : ℂ, Tendsto (fun e => Ordered.physical P n a b e h) (𝓝[>] 0) (𝓝 z) ∧
  HasSum (combine a b (fun u i j => chart P n u i j h)) z ∧
  (h < 1 → HasSum (fun d => combine a b (block P n) d * (h:ℂ)^(n+5+d)) z)

theorem remove_damping (hh : 0 < h) :
    Tendsto (fun e => Ordered.physical P n a b e h) (𝓝[>] 0)
      (𝓝 (Ordered.result P n a b 0 h)) := by
  have k (z : ℂ) (hz : z ≠ 0) :
      Tendsto (fun e => value P n (tilt z e) h) (𝓝[>] 0) (𝓝 (value P n (tilt z 0) h)) := by
    apply (value_cont P n h (show tilt z 0 ≠ 0 by simpa [tilt])).tendsto.comp
    exact (((continuous_ofReal.add continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds)
  apply (((k (-I) (neg_ne_zero.mpr I_ne_zero)).sub (k I I_ne_zero)).const_mul
    ((b:ℂ)-a)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (physical_eval P n a b he hh).symm

theorem fixed (hh : 0 < h) : Regular P n a b h :=
  ⟨_,remove_damping P n a b hh,inclusive P n a b hh.le,strict P n a b hh.le⟩

end MWZ.Central.Series
