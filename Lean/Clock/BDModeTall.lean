module
public import Clock.BDModeTallDrive
/-! The initial endpoint of the second adjoint has an extra power of
the cutoff. Its Abel average vanishes at strictly nonfolded momenta. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

variable {r m s d : ℝ} {u du v dv : Wave}

namespace Tall

def Vanishes (f : ℝ → Wave) : Prop :=
  (∀ e : ℝ, 0 < e → IntegrableOn (f e) (Ioi 1)) ∧
    Tendsto (fun e => ∫ t in Ioi (1:ℝ), f e t) (𝓝[>] 0) (𝓝 0)

variable {f g : ℝ → Wave}

private lemma Vanishes.add (a : Vanishes f) (b : Vanishes g) :
    Vanishes (fun e t => f e t+g e t) := by
  refine ⟨fun _ h => (a.1 _ h).add (b.1 _ h),?_⟩
  have p := a.2.add b.2
  rw [add_zero] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (integral_add (a.1 _ he) (b.1 _ he)).symm

private lemma Vanishes.sub (a : Vanishes f) (b : Vanishes g) :
    Vanishes (fun e t => f e t-g e t) := by
  refine ⟨fun _ h => (a.1 _ h).sub (b.1 _ h),?_⟩
  have p := a.2.sub b.2
  rw [sub_zero] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (integral_sub (a.1 _ he) (b.1 _ he)).symm

private lemma Vanishes.congr (a : Vanishes f)
    (eq : ∀ e t : ℝ, 0 < t → f e t = g e t) : Vanishes g := by
  have h (e : ℝ) : f e =ᵐ[volume.restrict (Ioi 1)] g e :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => eq e t (zero_lt_one.trans ht)
  exact ⟨fun e he => (a.1 e he).congr (h e),a.2.congr fun e => integral_congr_ae (h e)⟩

lemma branch (l p q : ℝ)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hs : s^2=1) (hx : r < p+q) :
    Vanishes (fun e t => weightAt e t * (edge p q m s 2 u du (-t) * C l r v (-t) 0)) := by
  have h (d : ℝ) (hd : d^2=1) :
      Vanishes (fun e => tailPlus m e (freqAt r s d (p+q))
        (part l r d (test p q r s d) (slope p q m) u du v)) := by
    obtain ⟨_,_,b⟩ := part_b l (test p q r s d) (slope p q m) hu bd hv bg hr hm hd
    have a := b 0 ⟨le_rfl,le_rfl⟩
    exact ⟨fun e he => a.integrablePlus _ _ he,
      a.limitPlus _ (gap hr hs hd hx) (part_drive l _ _ hu bd hv bg hr hm hs hx hd)⟩
  apply ((h 1 (by norm_num)).add (h (-1) (by norm_num))).congr
  intro e t ht
  rw [edge_resolve p q m s r u du hr hs ht]
  simp only [tailPlus,part]
  ring

lemma both (l p q : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (hx : r < p+q) :
    Vanishes (fun e t => weightAt e t * endpoint l p q V 2 t) := by
  have n : BDData r (-(-1)) V.u V.du := by simpa using V.posData
  have a := branch l p q V.negative V.negData V.free n V.pos hm (by norm_num) hx
  have b := branch l p q V.free V.posData V.negative V.negData V.pos hm (by norm_num) hx
  apply (a.sub b).congr
  intro e t _
  simp only [endpoint,ofReal_neg,ofReal_one,mul_sub]

end Tall

theorem endpoint_int (l p q : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (hx : r < p+q)
    {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun t => weightAt e t * endpoint l p q V 2 t) (Ioi (1:ℝ)) :=
  (Tall.both l p q V hm hx).1 e he

theorem endpoint_tail (l p q : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (hx : r < p+q) :
    Tendsto (fun e => ∫ t in Ioi (1:ℝ), weightAt e t * endpoint l p q V 2 t)
      (𝓝[>] 0) (𝓝 0) :=
  (Tall.both l p q V hm hx).2

end Clock.Bulk.SK.Initial
