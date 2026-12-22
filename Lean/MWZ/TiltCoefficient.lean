module
public import MWZ.TiltLate
/-! Moment in the hierarchy test after removing the future endpoint.
The inner signs have been summed before taking this integral. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe MWZ.Spectrum MWZ.FiniteCollapsed
variable (p : Model) {e : ℝ} {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (q u : Bool) {a : ℝ}

def valued (k l : Vec) (e : ℝ) :=
  sumEnd p q k l (fun _ => momentValue e (index p.m (!u)))

lemma second_limit {n : ℕ} {v : ℝ} {G : Weight n} {r : Fin n} (he : 0<e) (he' : e≤1)
    (reg : ∀ w, Order.acceptable w G) (gr : ∀ a, Spectrum.Uniform (G a))
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) (ha : a<0) :
    Tendsto (fun x => second (frame a x) e v G r) pos0 (𝓝 (momentValue e v G r)) := by
  apply (endpoint he reg gr (abs_moment he he' reg c m) a ha).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [frame,dite_eq_left (mem_Ioi.mp hx),dite_eq_left ⟨ha,mem_Ioi.mp hx⟩]
  rfl

include hk hl in
theorem value_at (he : 0<e) (he' : e≤1) (ha : a<0) (z : Order.Tag) :
    Tendsto (fun x => osc (frame a x) p q e k l u z) pos0 (𝓝 (valued p q u k l e z)) := by
  obtain ⟨R⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have i : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have j : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := arm_degrees R d D
  let v := index p.m (!u)
  rcases z with y|⟨_|_,y⟩
  · exact second_limit he he' (fun w => direct_reg w p k l (!q) y)
      (direct_growth p hl hk (!q) y) c (fun _ => single R hd hD i j (!q) v y) ha
  · exact second_limit he he' (fun w => mix_reg w p k l hl (!q) y)
      (mixed_growth p hl hk (!q) y) b (fun _ => double R hd hD i j (!q) v y) ha
  · exact second_limit he he' (fun w => mix_reg w p l k hk (!q) y)
      (mixed_growth p hk hl (!q) y) b (fun _ => double R hd hD j i (!q) v y) ha

variable (K : Mom) (hj : 0<mag (K 1)) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3))
def result (e : ℝ) :=
  deltaWeight p.m 1 u u * Flux.residue p (mag (K 1)) q true (index p.m u) *
    ∑ z : Order.Tag, valued p q u (K 2) (K 3) e z

abbrev surfaces := (atBot : Filter ℝ) ×ˢ pos0

include h2 h3 in
theorem joint_coeff (he : 0<e) (he' : e≤1) (hlam : 0<p.l) :
    Tendsto (fun t => strength p K hj (frame t.1 t.2) q u e) surfaces (𝓝 (result p q u K e)) := by
  have A := ((Flux.past p hj q true hlam (index p.m u)).const_mul (deltaWeight p.m 1 u u)).comp
    (show Tendsto Prod.fst surfaces atBot from tendsto_fst)
  have B := (tendsto_finsetSum Finset.univ (fun z _ => value_at p h2 h3 q u he he'
    (show (-1:ℝ)<0 by norm_num) z)).comp (show Tendsto Prod.snd surfaces pos0 from tendsto_snd)
  apply (A.mul B).congr'
  have j : Tendsto Prod.fst surfaces atBot := tendsto_fst
  have y : Tendsto Prod.snd surfaces pos0 := tendsto_snd
  filter_upwards [j.eventually (eventually_lt_atBot (0:ℝ)),
    y.eventually self_mem_nhdsWithin] with t ht hx
  simp only [Function.comp_apply,strength,Spectrum.left,frame,
    dite_eq_left (And.intro ht (mem_Ioi.mp hx)),dite_eq_left (And.intro (by norm_num : (-1:ℝ)<0) (mem_Ioi.mp hx))]
  apply congrArg₂ (· * ·) rfl
  apply Finset.sum_congr rfl
  intro z _
  rcases z with _|⟨_|_,_⟩ <;> rfl
end MWZ.Tilt
