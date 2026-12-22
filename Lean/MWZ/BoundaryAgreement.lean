module
public import MWZ.BDOrderBCBridge

/-! Compare an actual switched family with an actual contour family.
The late counterterm, if needed, belongs to the family on both sides.
The past endpoint has already been sent to infinity in the joint
(angle, observation time) statement. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.BoundaryAgreement
open MWZ.Spectrum MWZ.Orders
variable {X Y : Orders.Field} {v : ℂ}

/-- The physical family keeps the same real observation surface when
the two SK contours have opposite tilts. The angular neighbourhood is
allowed to depend on the fixed nonzero momentum. -/
def Match (X Y : Orders.Field) :=
  ∀ᶠ θ in pos0, ∀ᶠ r in future, ∃ w : ℂ,
    Twice pos0 atBot (fun e T => X e (T,r)) w ∧
    Tendsto (fun T => Y θ (T,r)) atBot (𝓝 w)

structure Agreement (X Y : Orders.Field) (v : ℂ) : Prop where
  real : Proven X v
  diagonal : Twice pos0 pos0 (fun e r => X e (Orders.diagonal r)) v
  common : ∃ L : Wave, Tendsto L future (𝓝 v) ∧
    (∀ᶠ r in future, Twice pos0 atBot (fun e T => X e (T,r)) (L r)) ∧
    (∀ᶠ θ in pos0, ∀ᶠ r in future,
      Tendsto (fun T => Y θ (T,r)) atBot (𝓝 (L r)))
  contour : BDOrderBC.BD Y v

theorem compare (p : Proven X v) (h : Match X Y) : Agreement X Y v := by
  obtain ⟨L,k,d⟩ := p.switchBeforeLate
  have j : ∀ᶠ θ in pos0, ∀ᶠ r in future,
      Tendsto (fun T => Y θ (T,r)) atBot (𝓝 (L r)) := by
    filter_upwards [h] with θ u
    filter_upwards [u,d] with r t f
    obtain ⟨w,H,s⟩ := t
    rw [BDOrderBC.unique f H]
    exact s
  exact ⟨p,p.linked,⟨L,k,d,j⟩,j.mono fun _ a => ⟨L,k,a⟩⟩

def JointMatch (X Y : Orders.Field) :=
  ∀ᶠ z in (pos0 ×ˢ future), ∃ w : ℂ,
    Twice pos0 atBot (fun e T => X e (T,z.2)) w ∧
    Tendsto (fun T => Y z.1 (T,z.2)) atBot (𝓝 w)

structure Joint (X Y : Orders.Field) (v : ℂ) : Prop extends Agreement X Y v where
  existsPast : ∀ᶠ z in (pos0 ×ˢ future),
    Tendsto (fun T => Y z.1 (T,z.2)) atBot (𝓝 (Orders.past (Y z.1) z.2))
  joint : Tendsto (fun z => Orders.past (Y z.1) z.2) (pos0 ×ˢ future) (𝓝 v)

lemma joint_compare (p : Proven X v) (h : JointMatch X Y) : Joint X Y v := by
  obtain ⟨L,k,d⟩ := p.switchBeforeLate
  have b : ∀ᶠ z in (pos0 ×ˢ future),
      Tendsto (fun T => Y z.1 (T,z.2)) atBot (𝓝 (L z.2)) := by
    filter_upwards [h,tendsto_snd.eventually d] with z j f
    obtain ⟨w,H,s⟩ := j
    rw [BDOrderBC.unique (show Twice pos0 atBot (fun e T => X e (T,z.2)) (L z.2) from f) H]
    exact s
  refine ⟨compare p ?_,?_,(k.comp tendsto_snd).congr' ?_⟩
  · obtain ⟨_,s,_,t,u⟩ := eventually_prod_iff.mp h
    exact s.mono fun _ i => t.mono fun _ j => u i j
  · filter_upwards [b] with z j
    rw [Orders.past,j.limUnder_eq]
    exact j
  · filter_upwards [b] with z j using j.limUnder_eq.symm

lemma of_rel (h : BDOrderBC.Rel X Y) (p : Proven X v) : Joint X Y v := by
  apply joint_compare p
  exact eventually_prod_iff.mpr ⟨_,h,_,self_mem_nhdsWithin,fun {_} i {_} j => i _ j⟩

lemma Joint.path (h : Joint X Y v) {ι : Type*} {f : Filter ι}
    {θ r : ι → ℝ} (g : Tendsto θ f pos0) (k : Tendsto r f future) :
    (∀ᶠ i in f, Tendsto (fun T => Y (θ i) (T,r i)) atBot (𝓝 (Orders.past (Y (θ i)) (r i)))) ∧
    Tendsto (fun i => Orders.past (Y (θ i)) (r i)) f (𝓝 v) :=
  ⟨(g.prodMk k).eventually h.existsPast, h.joint.comp (g.prodMk k)⟩

end MWZ.BoundaryAgreement
