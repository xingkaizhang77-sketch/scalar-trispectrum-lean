module
public import MWZ.OrderClean
/-! Change the reference order, including equal hard scales. Each
rectangular product and its ordered complement move together. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
variable (w : Cutoffs) (p : Model) {u v : ℕ}

lemma switch (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (hf : Late.Regular F) (hg : Late.Regular G) :
    tensor (pack w 1 p.m F i) (pack w 1 p.m G j) false -
      tensor (pack w 1 p.m F i) (pack w 1 p.m G j) true =
    against w F i (act w p.m G j) - against w G j (act w p.m F i) := by
  let e := finSumFinEquiv (m := u) (n := v)
  let H : Weight (u+v) := fun a t => F (a ∘ fst e) (t ∘ fst e) * G (a ∘ snd e) (t ∘ snd e)
  have c : Late.Regular H := by
    intro r a
    exact ((hf r (a ∘ fst e)).comp (continuous_pi (fun l => continuous_apply (fst e l))).continuousOn
        (show MapsTo (fun t : Times (u+v) => t ∘ fst e) (box r (u+v)) (box r u) from
          fun _ ht l _ => ht (fst e l) (mem_univ _))).mul
      ((hg r (a ∘ snd e)).comp (continuous_pi (fun l => continuous_apply (snd e l))).continuousOn
        (show MapsTo (fun t : Times (u+v) => t ∘ snd e) (box r (u+v)) (box r v) from
          fun _ ht l _ => ht (snd e l) (mem_univ _)))
  have eq (f : Bool) := separate (m := p.m) w one_pos one_pos one_pos f c (fst e i) (snd e j)
  have r (f : Bool) :
      segment w H (fst e i) (snd e j) (Clock.BD.Schlafli.approxMode 1 p.m) =
      tensor (pack w 1 p.m F i) (pack w 1 p.m G j) f + run w p.m F G i j f := by
    rw [eq f,factorize w e (H := H) F G i j f p.m one_pos one_pos one_pos (fun _ _ => rfl),
      both w p.m e (H := H) F G i j f c (fun _ _ => rfl),product_eq]
  have z := (r false).symm.trans (r true)
  simp only [run,ite_true,Bool.false_eq_true,ite_false] at z
  exact sub_eq_sub_iff_add_eq_add.mpr (z.trans (add_comm _ _))

lemma switched (i j k l : Vec) (q : Bool) (x : Option Bool) (y : Bool) (hl : 0 < mag l) :
    tensor (D w p 1 i j q x) (H w p 1 k l (!q) y) false -
      tensor (D w p 1 i j q x) (H w p 1 k l (!q) y) true =
    against w (Split.direct p i j q x) 0 (act w p.m (Split.mixed p k l (!q) y) 0) -
    against w (Split.mixed p k l (!q) y) 0 (act w p.m (Split.direct p i j q x) 0) :=
  switch w p _ _ _ _ (fun c => direct_reg c p i j q x) (fun c => mix_reg c p k l hl (!q) y)

def mirror (K : Mom) : Mom := fun n => K (if n<2 then n+2 else n-2)

lemma mirror_band {K : Mom} {d D : ℝ} (hk : Late.HardBand d D K) :
    Late.HardBand d D (mirror K) := fun n hn => hk _ (by split <;> omega)
end MWZ.Order
