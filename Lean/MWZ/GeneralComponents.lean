module
public import MWZ.GeneralReading

/-! The mode labels are compared before the real part and the charge
sum. No convergence of the oscillatory phase itself is necessary. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

open MWZ.Moving (column joinedAt out)

def legs (X : ℝ → Mom) (b : ℕ) (p : Model) (s : ℝ) :=
  side p (X s b) (X s (b+1))

def printed (p : Model) (k l : ℝ) (s : ℝ) : ℂ :=
  TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k l l s

def actual (p : Model) (K : Mom) (s : ℝ) : ℂ :=
  TeX.collapsedFinite p.α p.Λ p.c p.l p.m
    (mag (K 0)) (mag (K 1)) (mag (K 2)) (mag (K 3)) s

structure Components (p : Model) (X : ℝ → Mom) (j r : Vec) : Prop where
  lhs : GeneralSew.Converges p j (legs X 0 p)
  rhs : GeneralSew.Converges p r (legs X 2 p)
  nonlocalTerms : ∀ q u : Bool,
    Tendsto (fun s => joinedAt s p.m u (legs X 0 p s q) (legs X 2 p s (!q)) -
      joinedAt s p.m u (out p j q) (out p r (!q))) pos0 (𝓝 0)
  localTerms : ∀ q u : Bool,
    Tendsto (fun s => tensor (column 1 p.m u (legs X 0 p s q))
        (column 1 p.m (!u) (legs X 2 p s (!q))) (flipAt (X s)) -
      tensor (column 1 p.m u (out p j q)) (column 1 p.m (!u) (out p r (!q)))
        (flipAt (X s))) pos0 (𝓝 0)
  assembled : Tendsto (fun s => rect p (X s) s - Moving.paper p j r s) pos0 (𝓝 0)
  sameAtTie : mag j = mag r → ∀ s f, (∑ q : Bool, tensor (Moving.answer p s j q)
    (Moving.answer p s r (!q)) f) = Moving.foldedValue p j r s

structure Result (p : Model) (k l : ℝ) (X : ℝ → Mom) : Prop where
  orderedEnds : ∀ᶠ s in pos0, Fixed p (X s) s
  fullError : Tendsto (fun s => GeneralDiff.value p (X s) s) pos0 (𝓝 0)
  branches : ∃ j r, mag j=k ∧ mag r=l ∧ Components p X j r
  finite : Tendsto (fun s => read p (X s) s - printed p k l s) pos0 (𝓝 0)
  varying : Tendsto (fun s => read p (X s) s - actual p (X s) s) pos0 (𝓝 0)
  sampled : ∀ n, Tendsto (fun s => read p (X s) s - ExchangeDiff.restoredTree p k l n s)
    pos0 (𝓝 0)
  unsampled : ∀ n, Tendsto (fun s => read p (X s) s -
    Central.wave p n (Probe.Geometry.quad k l 0) s) pos0 (𝓝 0)

variable {k l : ℝ} {p : Model} {X : ℝ → Mom}
  {P : Bool → Wave} {g : Action.Grad} {pot f v : Wave}

lemma recover {F R Z : ℝ → ℂ} (r : Tendsto R pos0 (𝓝 0))
    (t : Tendsto (fun s => F s - Z s) pos0 (𝓝 0)) :
    Tendsto (fun s => R s + F s - Z s) pos0 (𝓝 0) := by
  simpa only [← add_sub_assoc,add_zero] using r.add t

lemma contrast {F R Z : ℝ → ℂ} (r : Tendsto (fun s => F s - Z s) pos0 (𝓝 0))
    (t : Tendsto (fun s => R s - Z s) pos0 (𝓝 0)) :
    Tendsto (fun s => F s - R s) pos0 (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_zero] using r.sub t

theorem result (h : EOM p g pot f v) (bg : f 0 = p.BG) (hp : Physical p P)
    (ha : p.α ≠ 0) (hk : 0<k) (hl : 0<l) (ed : ExchangeDiff.OrderedEnds p k l)
    (path : Path k l X) : Result p k l X := by
  obtain ⟨a,b,c,d⟩ := path.arms
  obtain ⟨m,n⟩ := path.soft
  let K := Probe.Geometry.quad k l 0
  obtain ⟨_,hj,_,hr⟩ := Probe.Geometry.lengths hk hl (left_mem_Icc.mpr (lt_min hk hl).le)
  change mag (K 1) = k at hj
  change mag (K 3) = l at hr
  obtain ⟨L,A⟩ := arm (i:=fun s => X s 0) (j:=fun s => X s 1) hp ha hk a b m hj
  obtain ⟨R,B⟩ := arm (i:=fun s => X s 2) (j:=fun s => X s 3) hp ha hl c d n hr
  obtain ⟨e,z⟩ := fixed h bg hk hl path L R
  have t : 0<mag (K 1) := hj.symm ▸ hk
  have w : 0<mag (K 3) := hr.symm ▸ hl
  rw [← hj] at a b
  rw [← hr] at c d
  have u := GeneralSew.agrees (X:=X) a b c d
  have C := GeneralSew.sew t w ha A B u
  have V := GeneralSew.moving t w ha A B u a b c d
  have same : Tendsto (fun s => read p (X s) s - printed p k l s) pos0 (𝓝 0) := by
    have T := recover z C
    simp only [Moving.paper,hj,hr] at T
    exact T
  refine ⟨e,z,⟨K 1,K 3,hj,hr,A,B,GeneralSew.diagonal A B,
      GeneralSew.opposite A B (fun s => flipAt (X s)),C,fun eq => GeneralSew.equal_order p eq⟩,
    same,recover z V,fun n => contrast same (ed.soft n),?_⟩
  intro n
  obtain ⟨_,H⟩ := Probe.Geometry.realizable hk hl
  apply same.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have m := Central.measured p n s H ha hs
  rw [(Central.evaluation p n K s (Central.sorted H).1 m).1]
  have i : Central.windowValue p K s = printed p k l s := by
    have eq := (Central.finite p n s H ha hs _).mp m
    change Central.windowValue p K s = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m
      (mag (K 1)) (mag (K 1)) (mag (K 3)) (mag (K 3)) s : ℂ) at eq
    rw [hj,hr] at eq
    exact eq
  rw [i]

end MWZ.General
