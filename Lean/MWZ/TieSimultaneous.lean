module
public import MWZ.TieProduct
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Joint readout of the two linear combinations of the same six unexpanded samples. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k r s δ : ℝ}
  (hk : 0<k) (kr : k<r) (hs : 0<s) (hd : 0<δ)

abbrev pathFilter := (atTop : Filter ℕ).curry pos0

def point (p : Model) (s : ℝ) (v : ℕ × ℝ) := (Sector.shrink p.m s v.1,v.2)

def sampleAt (k r s δ : ℝ) (z : Bool) (v : ℕ × ℝ) :=
  let t := point p s v
  Sector.six W p k r (t.1^((1:ℝ)/24)) δ t.2 t.1 z

include hs in
lemma path_tends : Tendsto (point p s) pathFilter (pos0.curry pos0) := by
  have t := Sector.shrinking p.m (Action.mu_pos p.principal) hs
  rw [tendsto_iff_forall_eventually_mem]
  intro u hu
  change ∀ᶠ x in pos0.curry pos0, x∈u at hu
  rw [eventually_curry_iff] at hu
  rw [pathFilter,eventually_curry_iff]
  exact t.eventually hu

lemma well : NeBot pathFilter := by
  refine ⟨fun e => ?_⟩
  have u : ∀ᶠ _ in pathFilter, False := by rw [e]; simp
  rw [pathFilter,eventually_curry_iff] at u
  obtain ⟨_,v⟩ := u.exists
  obtain ⟨_,a⟩ := v.exists
  exact a

def crossAt (s δ : ℝ) :=
  together p (Geometry.quad k r 0) (shape hk kr).1 (shape hk kr).2.1 s W.b δ

include hb hp hs hd in
lemma at_soft :
    Tendsto (fun e => Sector.target W p k r e δ s true) pos0 (𝓝 (crossAt W p hk kr s δ)) := by
  obtain ⟨a,b,c,d,e⟩ := shape hk kr
  have g := quad hk (hk.trans kr)
  have ord : mag (Geometry.quad k r 0 0)+mag (Geometry.quad k r 0 1) <
      mag (Geometry.quad k r 0 2)+mag (Geometry.quad k r 0 3) := by
    obtain ⟨_,u,_,_,_,v,_,y,z⟩ := g
    rw [u,v,y,z]
    exact add_lt_add kr kr
  apply read_inner (products W hb p hp hd _ a b c d e s ord)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact Sector.exists_target W p hk (hk.trans kr) hs he.1 he.2.le hd.le true

include hb hp hs hd in
theorem joint :
    Tendsto (fun v => (sampleAt W p k r s δ false v,sampleAt W p k r s δ true v))
      pathFilter (𝓝 (OpenEnd.value p hk kr W.b δ,crossAt W p hk kr s δ)) := by
  have t := path_tends p hs
  refine ((OpenEnd.read W hb p hp hd hk kr).comp t).prodMk_nhds ?_
  have a := (Sector.diagonal p hk (hk.trans kr) true (fun _ => W) δ hd.le).comp t
  have b := ((at_soft W hb p hp hk kr hs hd).comp Tilt.diagonal_rate.1).comp
    ((show Tendsto Prod.fst (pos0.curry pos0) pos0 from tendsto_fst.mono_left curry_le_prod).comp t)
  have y := a.add b
  rw [zero_add] at y
  apply y.congr'
  filter_upwards with v
  simp only [Function.comp_apply,point,sampleAt,Sector.target,Sector.turns p _ true hs,sub_add_cancel]

end MWZ.Tie

