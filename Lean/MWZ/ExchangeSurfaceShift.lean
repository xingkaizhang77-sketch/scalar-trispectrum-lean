module
public import MWZ.ExchangeOrderSignal

/-! A bound on a closing shell uniform in the remaining real damping.
Translate and compress the finite-difference mesh so that every sample
still has damping at most one. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Pure MWZ.Probe MWZ.Moving

lemma half_diff (f : ℝ → ℂ) (a e : ℝ) (n : ℕ) (y : ℝ) :
    diff e (fun t => f (a+t/2)) n y = diff (e/2) f n (a+y/2) := by
  induction n generalizing y with
  | zero => rfl
  | succ n h => rw [diff,diff,h,h,show a+(y+e)/2 = a+y/2+e/2 by ring]

lemma half_rate_bound {a s e : ℝ} (ha : 0≤a) (he : 0<e) :
    Tilt.rate s (a+e/2) ≤ 2^23 * Tilt.rate s e := by
  unfold Tilt.rate
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (e/2)^23)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left ha) 23)).trans_eq
  rw [div_pow]
  ring

variable {M : ℕ} {s x y A B : ℝ}

def Shiftable (F : ℝ → ℂ) (M : ℕ) (B x : ℝ) :=
  ∀ a e : ℝ, 0≤a → 0≤e → a+M*e≤1 → ‖diff e F M a‖ ≤ B*((2*e)^M/x^12)

lemma mesh {F : ℝ → ℂ} (h : Shiftable F M B x) (hb : 0≤B) (a : ℝ) (ha : 0≤a)
    (hA : a≤1/2) (e : ℝ) (he : 0≤e) (hm : M*e≤1) :
    ‖diff e (fun t => F (a+t/2)) M 0‖ ≤ B*((2*e)^M/x^12) := by
  rw [half_diff,zero_div,add_zero]
  apply (h a (e/2) ha (by positivity) (by linarith)).trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) M)
    (by positivity)

lemma shell_stable {F G : ℝ → ℂ} (hM : M=192*12+1) (h : 0≤A) (b : 0≤B)
    (hs : 0<s) (hs' : s≤1) (hy : 0<y) (hyx : y≤x) (hxy : x≤2*y) (hx : x≤1)
    (u : ∀ e : ℝ, 0<e → e≤1 → ‖F e - G e‖ ≤ A*Tilt.rate s e*x^((1:ℝ)/8))
    (f : Shiftable F M B x) (g : Shiftable G M B y) (a : ℝ) (ha : 0≤a) (hA : a≤1/2) :
    ‖F a-G a‖ ≤ costBound M (A*2^23) B*x^((1:ℝ)/192) := by
  have t := two_surface hM (show 0≤A*2^23 by positivity) b hs hs' hy hyx hxy hx
    (fun e => F (a+e/2)) (fun e => G (a+e/2)) (fun e he le => by
      apply (u _ (by positivity) (by linarith)).trans
      rw [mul_assoc A (2^23)]
      have q : 0<x := hy.trans_le hyx
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (half_rate_bound ha he) h)
        (by positivity)) (mesh f b a ha hA) (mesh g b a ha hA)
  simpa only [zero_div,add_zero] using t

lemma retract (H : ℝ → ℝ → ℂ) (z : ℂ) {a C : ℝ} (c : 0≤C) (ha : 0<a)
    (late : Tendsto (H 0) pos0 (𝓝 z))
    (bound : ∀ e, 0≤e → e≤1/2 → ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖H e x - H e y‖ ≤ C*x^a)
    (fixed : ∀ x : ℝ, 0<x → x≤1 → Tendsto (fun e => H e x) pos0 (𝓝 (H 0 x))) :
    (∀ᶠ e in pos0, Tendsto (H e) pos0 (𝓝 (limUnder pos0 (H e)))) ∧
    Tendsto (fun e => limUnder pos0 (H e)) pos0 (𝓝 z) := by
  let D := fun (e x : ℝ) => H e x - H 0 x
  have b : ∀ᶠ e in pos0, ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖D e x-D e y‖ ≤ (C+C)*x^a := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with e he
    intro x y hy h h' hx
    rw [show D e x-D e y = H e x-H e y-(H 0 x-H 0 y) by unfold D;abel,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound e he.1.le he.2.le x y hy h h' hx)
      (bound 0 le_rfl (by norm_num) x y hy h h' hx))
  obtain ⟨g,j⟩ := uniform_end (add_nonneg c c) ha b
    (fun x hx ht => by simpa only [sub_self,D] using (fixed x hx ht).sub_const (H 0 x))
  have l : ∀ᶠ e in pos0, Tendsto (H e) pos0 (𝓝 (limUnder pos0 (D e) + z)) := by
    filter_upwards [g] with e he
    simpa only [D,sub_add_cancel] using he.add late
  refine ⟨l.mono fun e he => by rw [he.limUnder_eq];exact he,?_⟩
  rw [← zero_add z]
  exact (j.add_const z).congr' (l.mono fun _ e => e.limUnder_eq.symm)
end MWZ.ExchangeDiff
