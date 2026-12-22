module
public import MWZ.ExchangeChargedSource
/-! Lift the fixed-regulator Green calculation to a source depending
on an arbitrary moving triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {a : Bool} {C : ℝ} {U V F G : ℝ → Wave}
    {k w f N : Wave} {z D : ℂ}

structure Smooth (U : ℝ → Wave) (k : Wave) (D : ℂ) : Prop where
  de : ∀ q, Free (k q) D (U q) (deriv (U q))
  slope : Tendsto (fun q => deriv (U q) (-1)) pos0 (𝓝 (deriv (U 0) (-1)))

lemma primitive_mode (g : Moving U C) (d : Smooth U k D)
    (j : Tendsto k pos0 (𝓝 (k 0))) (h : Phase w) (hz : z.re = -2)
    (hn : ∀ q, k q ^ 2 + w q ^ 2 ≠ 0) (n : ℕ) :
    Takes U (fun q => pw n z (w q)) ∧
    ∀ q x, x≤ -1 → primi (U q) (pw n z (w q)) x =
      value (k q) D z (w q) (U q) (deriv (U q)) x n := by
  have b (q x) (hx : x≤ -1) :=
    weighted_switch (g.size q) (d.de q) hx hz (h.imag q) (hn q) n
  refine ⟨⟨fun q x hx e he => mono_int (g.size q) hx (h.imag q) n z he,
    fun q x hx => by rw [primi,(b q x hx).limUnder_eq]; exact b q x hx,?_⟩,
    fun q x hx => (b q x hx).limUnder_eq⟩
  simp only [primi,(b _ (-1) le_rfl).limUnder_eq]
  exact value_limit (v:=fun q => deriv (U q)) (V:=deriv (U 0)) le_rfl hz (.of_forall g.size)
    (.of_forall fun q => (h.imag q).ge) h.moves g.point d.slope j (hn 0) D n

structure Ready (U V : ℝ → Wave) (k : Wave) (D : ℂ) (C : ℝ) extends Green U V k D C where
  u : Smooth U k D
  v : Smooth V k D

lemma Source.of_mono (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (g : Ready U V k D C) (h : Phase f) (d : Phase w) (hz : z.re= -2)
    (hn : ∀ q, k q ^ 2 + w q ^ 2 ≠ 0) (hs : f 0 + w 0 ≠ 0) (n : ℕ) :
    Source p P a U V f (fun q => pw n z (w q)) := by
  obtain ⟨l,l'⟩ := primitive_mode g.left g.u g.scale d hz hn n
  obtain ⟨r,r'⟩ := primitive_mode g.right g.v g.scale d hz hn n
  refine ⟨l,r,(ret_fits hp ha a g.toGreen h d hz (hn 0) hs n).equal ?_⟩
  intro q x hx
  simp only [ret,Wedge,l' q x hx,r' q x hx]

end MWZ.ExchangeCharged
