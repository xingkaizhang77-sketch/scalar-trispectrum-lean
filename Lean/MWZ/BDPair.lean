module
public import MWZ.OrigActionEnd
public import Clock.AppendixA
/-! The hard vertex, with the derivative contraction taken directly from
the original action. The comparison is BEFORE large-parameter scaling. -/

open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

def rotRead (P : MWZ.Window.Model) (y : ℝ) :=
  let a := Paper.readGraphs (AppendixA.pairGraphs P.α P.c P.l y)
  (-(P.α:ℂ)/(P.Λ:ℂ)^2 * (a.1 + a.2.1 + a.2.2.1 + a.2.2.2))

def actualDirect (P : MWZ.Window.Model) (y : ℝ) :=
  -(coupled P/P.Λ)*readValue (directSK (1/2) P.l y)

def actualMixed (P : MWZ.Window.Model) (y : ℝ) (hn : y ≠ 0) :=
  let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hn
  coupled P * (1/(P.Λ:ℂ)) * readValue (endpoint V P.c P.l)

lemma rotRead_eq (P : MWZ.Window.Model) (y : ℝ) (ha : P.α ≠ 0) (hm : 0 < P.m)
    (hy : y^2=P.m^2) :
    rotRead P y = -(P.α:ℂ)/(P.Λ:ℂ)^2 * (Clock.V (↑(1-P.c:ℝ)) (ix P.l) (Δ y) *
        PairFlux.contact (P.l+y) (1/2)) := by
  have h := AppendixA.readPair P.α P.c P.l P.m y ha hm hy
  have hh : Paper.readGraphs (AppendixA.pairGraphs P.α P.c P.l y) =
      Bulk.scale (PairFlux.contact (P.l+y) (1/2)) (Paper.rules P.α P.c P.l P.m y) := by
    unfold Paper.readGraphs
    rw [abel_eq h.1.2,abel_eq h.2.1.2,abel_eq h.2.2.1.2,abel_eq h.2.2.2.2]
  obtain ⟨hz,ht,hh',_⟩ := dictionary P.α P.l P.m y ha hy
  rw [← Clock.vertex_eq (↑(1-P.c:ℝ)) hz ht hh']
  simp only [rotRead,hh,Paper.vertices_match P.α P.c P.l P.m y,Bulk.scale,Clock.vertex]
  ring

lemma direct_eq_read (P : MWZ.Window.Model) (y : ℝ) (hn : y ≠ 0)
    (ha : P.α ≠ 0) (hy : y^2=P.m^2) :
    actualDirect P y = -(P.α:ℂ)/(P.Λ:ℂ)^2 *
      (P.c * (Δ y + ix P.l)/(Δ y - ix P.l) * PairFlux.contact (P.l+y) (1/2)) := by
  let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hn
  have d := abel_eq (read_direct V P.l).2
  have e (z t x : ℂ) : Bulk.current z t x = (z+t)*(3-z-t)*x/2 := by
    unfold Bulk.current move
    ring
  obtain ⟨hz,ht,hh,_⟩ := dictionary P.α P.l P.m y ha hy
  have h0 := (raw_factors (↑P.c) hz ht hh).1
  rw [actualDirect,readValue,d,e,coupled,MWZ.Window.Model.BG]
  have ha' := ofReal_ne_zero.mpr ha
  have hn' := ofReal_ne_zero.mpr P.scale_pos.ne'
  rw [neg_mul,neg_div] at h0
  have hc := congrArg Neg.neg h0
  rw [neg_neg] at hc
  rw [← hc]
  unfold Clock.C
  field_simp

theorem pair_reduced (P : MWZ.Window.Model) (y : ℝ) (hn : y ≠ 0)
    (ha : P.α ≠ 0) (hl : P.l ≠ 0) (hm : 0 < P.m) (hy : y^2=P.m^2) :
    actualDirect P y + (actualMixed P y hn + actualMixed P y hn) = rotRead P y := by
  have b : actualMixed P y hn + actualMixed P y hn = actualDirect P y *
    (-2*I*P.l/Δ y - 2*P.c*(P.l:ℂ)^2/(Δ y*(Δ y+ix P.l))) := restored P hn hl
  rw [b,direct_eq_read P y hn ha hy,rotRead_eq P y ha hm hy]
  have hz := delta_ne y
  have ht := (dictionary P.α P.l P.m y ha hy).2.1
  have nw : Δ y+ix P.l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  rw [Clock.V,show -2*I*P.l = -2*ix P.l by unfold ix; ring,
    show (P.l:ℂ)^2 = -(ix P.l)^2 by rw [phase_sq,neg_neg]]
  push_cast
  field_simp
  ring

open MeasureTheory
def fromDirectVertex (P : MWZ.Window.Model) (p : MWZ.Window.Vec) (y : ℝ)
    (s : ℂ) (hs : s^2=1) (b : Cutoffs) :=
  let U := lightMode (external (MWZ.Window.mag p) s hs)
  ∫ x in b.a..b.b, measureVertex (directAt P false p (-p) 0 U U (softLeg (Δ y) (ix P.l))) x

def fromDirectSK (P : MWZ.Window.Model) (p : MWZ.Window.Vec) (y : ℝ) (b : Cutoffs) :=
  (4*(MWZ.Window.mag p:ℂ)^6) * (fromDirectVertex P p y 1 (by norm_num) b -
    fromDirectVertex P p y (-1) (by norm_num) b)

lemma fromDirectSK_read (P : MWZ.Window.Model) (p : MWZ.Window.Vec) (y : ℝ)
    (hn : y ≠ 0) (hp : MWZ.Window.mag p = 1/2) :
    readValue (fromDirectSK P p y) = actualDirect P y := by
  have eq : fromDirectSK P p y = -(coupled P/P.Λ) • directSK (1/2) P.l y := by
    funext b
    have f (s : ℂ) (hs : s^2=1) : fromDirectVertex P p y s hs b =
        -(coupled P/P.Λ) * singleDirect b (external (MWZ.Window.mag p) s hs) P.l y := by
      simp only [fromDirectVertex,singleDirect,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      exact direct_action P p s hs (Δ y) x
    rw [fromDirectSK,f,f,hp]
    simp only [Pi.smul_apply,smul_eq_mul,directSK]
    ring
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  have h := read_direct V P.l
  rw [eq,actualDirect,readValue,readValue,abel_eq (h.scale _).2,abel_eq h.2]

theorem signed_hard_sum (P : MWZ.Window.Model) (p : MWZ.Window.Vec) (y : ℝ)
    (hp : MWZ.Window.mag p = 1/2) (hn : y ≠ 0) (ha : P.α ≠ 0) (hl : P.l ≠ 0)
    (hm : 0 < P.m) (hy : y^2=P.m^2) :
    readValue (fromDirectSK P p y) + (actualMixed P y hn + actualMixed P y hn) =
      rotRead P y := by
  rw [fromDirectSK_read P p y hn hp]
  exact pair_reduced P y hn ha hl hm hy
end MWZ.Original.Bridge
