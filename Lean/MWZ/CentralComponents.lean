module
public import MWZ.CentralRead
/-! Branch-level comparison before taking a real part. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.FiniteCollapsed MWZ.Original.Bridge

def productValue (P Q : End) (a b : ℝ) :=
  InIn.weight P.w Q.w a b * (P.coeff * conj Q.coeff)

lemma square_value (P Q : End) (a b : ℝ) :
    Evaluates (fixed P Q a b) (productValue P Q a b) := by
  apply (channel_eval P Q a b).congr
  intro e r hr hs
  rw [fixed_eq P Q 1,inin_eq _ _ _ _ _ _ _ hr hs]

variable (p : Model) (u : Bool) (h : ℝ)

def localValue :=
  let E := endAt p u
  cis (E.w * Real.log (1/h)) * productValue E E (left p u) (right p u)

def nonlocalValue (X : ℂ) :=
  let d := conj (BD.late (-p.m))*BD.late p.m*X
  (cis (p.l*Real.log (1/h)) * (if u then d else conj d)) *
    productValue (endAt p u) (endAt p (!u)) 1 1

theorem each_local (hh : 0 < h) (n : ℕ) :
    Evaluates (diagonalSK p n h u)
      (localValue p u h + seriesAt p n u h / factor h) := by
  have f := square_value (endAt p u) (endAt p u) (left p u) (right p u)
  have g := (evaluate p n u hh).scale (factor h)⁻¹
  have t : seriesAt p n u h = regularValue p n u h := (exact_ratio p n u hh).2.1.tsum_eq
  rw [t,div_eq_inv_mul]
  apply ((f.scale (cis ((endAt p u).w * Real.log (1/h)))).add g).congr
  intro e r _ _
  rw [diagonalSK,triangular_eq p n hh,div_eq_inv_mul (truncated p n u h e r)]

theorem each_cross (X : ℂ) :
    let d := conj (BD.late (-p.m))*BD.late p.m*X
    Evaluates (fun e r => (cis (p.l*Real.log (1/h)) * (if u then d else conj d)) *
      crossSK (endAt p u) (endAt p (!u)) (Real.exp (Real.log (1/h))) e r)
      (nonlocalValue p u h X) := by
  intro d
  apply ((square_value (endAt p u) (endAt p (!u)) 1 1).scale
    (cis (p.l*Real.log (1/h)) * (if u then d else conj d))).congr
  intro e r _ _
  rw [cross_eq,fixed_eq _ _ (Real.exp (Real.log (1/h)))]

def treeWave (K : Mom) (n : ℕ) (s : ℝ) :=
  SK.abel (treeFP p K n s) - pack K (fun b => seriesAt p n b (ratio K))

theorem from_windows (K : Mom) (n : ℕ) (s : ℝ) {z : ℂ} (a : Reads p K n s z) :
    treeWave p K n s = z := by
  obtain ⟨v,q,t,_⟩ := a
  have he : (fun b => seriesAt p n b (ratio K)) = v := funext fun b => (q b).2.1.tsum_eq
  rw [treeWave,SK.abel_eq t,he,add_sub_cancel_right]

theorem endpoint_match (ha : p.α ≠ 0) (hl : 0 < p.l) (P : Vec) (hp : mag P = 1/2)
    (hn : index p.m u ≠ 0) :
    (endIntegral p P (index p.m u) hn).coeff = (endAt p u).coeff := by
  have hy : (index p.m u)^2 = p.m^2 := by cases u <;> simp [index]
  rw [endAt,Ray.bulk_coeff p ha hy,end_coeff p P _ hn hp ha hl.ne' (Action.mu_pos p.principal) hy]

structure Components (K : Mom) (n : ℕ) (s : ℝ) : Prop where
  windows : treeWave p K n s = wave p n K s
  signed : ∀ b, Evaluates (diagonalSK p n (ratio K) b)
    (localValue p b (ratio K) + seriesAt p n b (ratio K) / factor (ratio K))
  crossed : ∀ b : Bool, let d := conj (BD.late (-p.m))*BD.late p.m*mixedPhase p K s
    Evaluates (fun e r => (cis (p.l*Real.log (1/ratio K)) * (if b then d else conj d)) *
      crossSK (endAt p b) (endAt p (!b)) (Real.exp (Real.log (1/ratio K))) e r)
      (nonlocalValue p b (ratio K) (mixedPhase p K s))
  both : ∀ b : Bool, ∀ P : Vec, mag P = 1/2 → ∀ h : index p.m b ≠ 0,
    (endIntegral p P (index p.m b) h).coeff = (endAt p b).coeff
  degrees : ∀ i d : ℕ, i ∈ Finset.range 5 → d ∈ Finset.range (n+4-i+1) → i+d ≤ n+4
  powers : ∀ w : ℝ, ∀ i : ℕ, Δ w ≠ (i:ℂ)

theorem components (K : Mom) (n : ℕ) (s : ℝ) (hr : 0 < ratio K)
    (ha : p.α ≠ 0) (hl : 0<p.l) (a : Reads p K n s (wave p n K s)) :
    Components p K n s :=
  ⟨from_windows p K n s a,fun b => each_local p b _ hr n,
   fun b => each_cross p b _ _,fun b => endpoint_match p b ha hl,
   fun _ _ => jet_degree n,distinction⟩

end MWZ.Central
