module
public import Clock.OrderedTailTest
public import Clock.Wightman
/-! The difference channel of the collapsed signal including (A.12).
Use the rectangular finite parts of `inin` and the common physical
time cutoff of `tested`. Both regulators are removed before h→0. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

/-- Add the ordered correction back to the rectangular term, then
divide by the response to the difference-frequency power. -/
def oriented (p : End) (n : ℕ) (a b h : ℝ) : Reg := fun e r =>
  (test (n+5) (fun x => (x:ℂ)^(Δ (-p.w))*inin p p (1/x) a b e r) h +
    tested p n a b h e r) / (detect (n+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w)))

def difference (α d l m : ℝ) (n : ℕ) (h : ℝ) : Reg := fun e r =>
  let p := line α d l m (-m)
  let T := oriented p n (normSq (BD.late m)) (normSq (BD.late (-m))) h e r
  ↑(8*m/Real.pi)*(T+conj T)

private lemma split (p : End) (n : ℕ) (a b e : ℝ) {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) (hs : r < 1) :
    oriented p n a b h e r = inin p p 1 a b e r +
      tested p n a b h e r / (detect (n+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w))) := by
  simp only [oriented,add_div,inin_eq _ _ _ _ _ _ _ hr hs]
  simp_rw [mul_comm _ (channel p p a b e r)]
  exact congrArg (· + _) (calibration (n+5) (-p.w) (channel p p a b e r) hh)

/-- The real coefficient from the two orientations, with no
assumption that the ordered correction vanishes. -/
theorem difference_eval (α d l m : ℝ) (n : ℕ) (ha : α ≠ 0) (hm : 0 < m) :
    ∃ F : Wave, (∀ h : ℝ, 0 < h → Evaluates (difference α d l m n h) (F h)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 (↑(cosineCoeff d l m):ℂ)) := by
  let p := line α d l m (-m)
  let a := normSq (BD.late m)
  let b := normSq (BD.late (-m))
  obtain ⟨G,he,hg⟩ := readout_zero p n a b (-p.w)
  let A := amplitude (n+5) (-p.w) G
  let c : ℂ := ↑(8*m/Real.pi)
  refine ⟨fun h => (↑(cosineCoeff d l m):ℂ)+c*(A h+conj (A h)),?_,?_⟩
  · intro h hh
    have t : Evaluates (fun e r => tested p n a b h e r /
        (detect (n+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w)))) (A h) := by
      simp only [A,amplitude,div_eq_inv_mul]
      exact (he h hh).scale _
    apply ((BD.difference_eval α d l m ha hm).add ((t.add t.bar).scale c)).congr
    intro e r hr hs
    simp only [BD.difference,difference,split _ _ _ _ _ hh hr hs,c,p,a,b,map_add]
    ring
  · have t : Tendsto (fun h => conj (A h)) (𝓝[>] 0) (𝓝 (conj (0:ℂ))) :=
      (continuous_star.continuousAt.tendsto.comp hg)
    simpa [A] using (((hg.add t).const_mul c).const_add (↑(cosineCoeff d l m):ℂ))

end Clock.InIn.Ordered
