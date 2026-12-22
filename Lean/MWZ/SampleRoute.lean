module
public import MWZ.SampleChannel
/-! Insert both switches before separating the two factors and the time ordering. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

variable {n u v : ℕ}

def combine (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (f : Bool) (s m : ℝ) (part : Bool) :=
  if part then Order.run w m (tilt (first e δ f) F) (tilt (last e δ f) G) i j f
  else product w (tilt (first e δ f) F) (tilt (last e δ f) G) i j s m f

lemma cut (σ : Fin u ⊕ Fin v ≃ Fin n) {H : Weight n} (F : Weight u) (G : Weight v)
    (i : Fin u) (j : Fin v) (f : Bool) {K L : ℝ} (hs : 0<s) (a : 0<K) (b : 0<L)
    (u : Late.Regular H)
    (together : ∀ A t, H A t = F (A ∘ fst σ) (t ∘ fst σ) * G (A ∘ snd σ) (t ∘ snd σ)) :
    segment w (tilt e (side δ σ f H)) (fst σ i) (snd σ j) (approxMode s p.m) =
      combine w e δ F G i j f s p.m false + combine w e δ F G i j f 1 p.m true := by
  have r : Late.Regular (tilt e (side δ σ f H)) := fun w => Common.regular w e (reg δ σ f u w)
  have bth (A : Signs n) (t : Times n) : tilt e (side δ σ f H) A t =
      tilt (first e δ f) F (A ∘ fst σ) (t ∘ fst σ) * tilt (last e δ f) G (A ∘ snd σ) (t ∘ snd σ) := by
    rw [tilt,side,← mul_assoc,separate e δ σ,together,tilt,tilt,mul_mul_mul_comm]
  rw [Split.separate w hs a b f r,factorize w σ _ _ i j f p.m hs a b bth,Order.both w p.m σ _ _ i j f r bth]
  rfl

def route (s : ℝ) (k : Mom) (q : Bool) (t : Bool) : Pick → ℂ
  | .a x y => combine w e δ (Split.direct p (k 0) (k 1) q x)
      (Split.direct p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t
  | .b x y => combine w e δ (Split.direct p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t
  | .c x y false => combine w e δ (mixed p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t
  | _ => 0

set_option maxHeartbeats 1500000 in
theorem one (q : Bool) (hs : 0<s) (hd : 0<d) (hk : HardBand d D k)
    (i : Pick) (hi : allowed i = true) :
    graph p k (approxMode s p.m) e δ q w i =
      route w p e δ s k q false i + route w p e δ 1 k q true i := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  have a := add_pos (h 0 (by decide)) (h 1 (by decide))
  have b := add_pos (h 2 (by decide)) (h 3 (by decide))
  let flip := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))
  cases i with
  | a x y =>
    apply cut w p e δ (finSumFinEquiv (m := 1) (n := 1)) (H := weightA p k q x y)
      (Split.direct p (k 0) (k 1) q x) (Split.direct p (k 2) (k 3) (!q) y) 0 0 flip hs a b (regA p k q x y)
    intro i t
    simp only [weightA,Split.direct,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 1)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 1)) 0 = 1 by rfl]
    ring
  | b x y =>
    apply cut w p e δ (finSumFinEquiv (m := 1) (n := 2)) (H := weightB p k q x y)
      (Split.direct p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip hs a b (regB p k q x y (h 3 (by decide)))
    intro i t
    simp only [weightB,Split.direct,Split.mixed,prop,Dline,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 2)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 0 = 1 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 1 = 2 by rfl]
    ring
  | c x y j =>
    cases j
    · apply cut w p e δ crossPerm (H := weightC p k q x y)
        (mixed p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip hs a b (regC p k q x y (h 1 (by decide)) (h 3 (by decide)))
      intro i t
      simp only [weightC,Split.mixed,prop,Dline,Function.comp_apply,
        show fst crossPerm 0 = 0 by rfl, show snd crossPerm 0 = 1 by rfl,
        show fst crossPerm 1 = 2 by rfl, show snd crossPerm 1 = 3 by rfl]
      ring
    · contradiction
  | _ => contradiction

end MWZ.Sample
