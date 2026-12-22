module
public import MWZ.CrossSource
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k=mag l) (q y a : Bool) (v : ℝ)

lemma restricted {n : ℕ} {e b : ℝ} (he : 0<e) (hb : b<0)
    {G : Weight n} (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) :
    OpenEnd.right b e v G j = ∫ t in Span.region b n, Tilt.signed e v G j t ∂Window.base Tilt.allTime n := by
  have f := fun a => Rate.outer_int hg u j v a hb he
  simp only [Tilt.open_at b hb,Tilt.signed,Tilt.signedEnd,Finset.mul_sum,← mul_assoc,
    OpenEnd.right,OpenEnd.final,mul_one]
  exact (integral_finsetSum _ (fun i _ => f i)).symm

include hl eq in
lemma complete {e : ℝ} (he : 0<e) (he' : e≤1) (b : ℝ) :
    (∑ a, blockAt p k l q y a v e b) =
      ∫ t in Span.region b 2, Tilt.signed e v (Split.mixed p k l q y) 0 t ∂Rate.space := by
  have a : Rate.domain b 0 false = Span.region b 2 := by
    ext t
    simp [Rate.domain,Span.region,Pi.le_def,Fin.forall_fin_two]
  rw [← signs p q y v k l e]
  simp only [blockAt,Rate.sliced,a,Finset.sum_apply]
  exact (integral_finsetSum _ (fun i _ =>
    (Rate.source_int p hl eq q y i v e false he he').integrableOn)).symm

include hl eq in
lemma mix_end :
    near (fun x => OpenEnd.right x.2 x.1 v (Split.mixed p k l q y) 0 -
      Tilt.momentValue x.1 v (Split.mixed p k l q y) 0) := by
  have z := total (fun a => block_limit p hl eq q y a v)
  apply z.congr
  filter_upwards [Shore.eventual] with x hx
  have u := complete p hl eq q y v hx.1.1 hx.1.2.le
  rw [Finset.sum_sub_distrib,u,u,restricted v hx.1.1 hx.2.2
    (fun W => mix_reg W p k l hl q y) (mixed_growth p hl (eq.symm ▸ hl) q y)]
  have g : ∀ᵐ t ∂Rate.space, t ∈ Span.region 0 2 := (Tilt.support 2).mono
    fun _ h i _ => (h i).le
  rw [show Rate.space.restrict (Span.region 0 2) = Rate.space from
    Measure.restrict_eq_self_of_ae_mem g]
  rfl

end MWZ.Cross
