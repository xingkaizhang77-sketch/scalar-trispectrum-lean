module
public import MWZ.TiltWeight
/-! Analysis of one weighted ordered graph summed over the earlier end.
The two coefficients are given by integrals on an unbounded domain. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

def ordered (i j : Vec) (e : ℝ) (F : ℝ → Weight n) (r : Fin n) (h : ℝ) :=
  if hh : 0<h then ∑ x, against (phys w hh) (tilt (e/h) (F h)) r (clean (phys w hh) p i j q x)
  else 0

def first (k e : ℝ) (G : Weight n) (r : Fin n) :=
  ∑ u : Signs n, ∫ y, tilt e G u y * Mean.plain p q k (u r) (y r) ∂Window.base (past w.b) n

def second (w : Cutoffs) (e v : ℝ) (G : Weight n) (r : Fin n) :=
  ∑ u : Signs n, ∫ y, tilt e G u y * Bulk.power (Δ v) (y r) ∂Window.base (past w.b) n

lemma moment (he : 0<e) (v : ℝ) (r : Fin n) {G : Weight n}
    (reg : ∀ w, acceptable w G) (bnd : ∀ a, Uniform (G a)) :
    Tendsto (closeEnd w (aux e G) r v e) (𝓝[>] 0) (𝓝 (second w e v G r)) := by
  have t := grow_end w v r (fun u => regular he.le (reg u))
    (fun a => control (G := G) he.le (bnd a)) he
  unfold second
  rw [← tilt_aux he.le]
  simpa only [openEnd,Spectrum.full,neg_neg,Spectrum.weighted,Spectrum.raw,damp,mul_assoc] using t

include hi in
lemma weighted_limit (he : 0<e) (eq : mag i = mag j)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ h : ℝ, ∀ hh : 0<h, acceptable (phys w hh) (F h))
    (hg : ∀ w, acceptable w G) (bnd : ∀ a, Uniform (G a))
    (j' : ∀ h : ℝ, ∀ hh : 0<h, w.a ≤ h*w.b →
      ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
        (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
          ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ h : ℝ, 0<h → ∀ a t, t ∈ box (back w h) n →
      F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    Tendsto (fun h : ℝ => (ordered w p q i j e F r h - (h:ℂ)^3 * first w p q (mag j) e G r) /
       (h:ℂ)^(9/2:ℂ) + ∑ u : Bool, wave p q u h *
         (left p hj q w.a u * second w e (index p.m (!u)) G r)) (𝓝[>] 0) (𝓝 0) := by
  let A := fun h => aux (e/h) (F h)
  let B := aux e G
  have hc (h : ℝ) (hh : 0<h) : acceptable (phys w hh) (A h) :=
    regular (div_pos he hh).le (hf h hh)
  have hd (v : Cutoffs) : acceptable v B := regular he.le (hg v)
  have l (h : ℝ) (hh : 0<h) (a : Signs n) (t : Times n) (ht : t ∈ box (back w h) n) :
      A h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * B a t :=
    scaled hh (k h hh a t ht)
  have x := Span.ratio w p hi hj q he eq r A B hd (fun _ => bound he.le bnd w.hb)
    (fun h hh u => pull w p hi hj q eq e r A B hh (hc h hh) (j' h hh u) (l h hh))
  have diff (u : Bool) : Tendsto (fun h => wave p q u h *
      (left p hj q w.a u * (second w e (index p.m (!u)) G r -
       closeEnd w B r (index p.m (!u)) e h))) (𝓝[>] 0) (𝓝 0) := by
    have a := (((moment w he (index p.m (!u)) r hg bnd).const_sub
      (second w e (index p.m (!u)) G r)).const_mul (left p hj q w.a u)).norm
    rw [sub_self,mul_zero,norm_zero] at a
    apply squeeze_zero_norm' _ a
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [norm_mul,unit p q u (mem_Ioi.mp hh),one_mul]
  have t := x.add (tendsto_finsetSum Finset.univ fun u _ => diff u)
  rw [Finset.sum_const_zero,add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually
    (Ioo_mem_nhdsLT w.ha)] with h hh u
  have hp := mem_Ioi.mp hh
  have o : ordered w p q i j e F r h = orderedArm w p q i j e A r h := by
    simp only [ordered,orderedArm,dite_eq_left hp,A,tilt_aux (div_pos he hp).le]
  have m : first w p q (mag j) e G r = leadingAt w p (mag j) q e B r := by
    simp only [first,leadingAt,B,tilt_aux he.le]
  rw [o,m,isolate w p hi hj q e r A B hp eq (hc h hp) (hd _) (j' h hp u.1.le) (l h hp)]
  have d : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hp.ne'))
  simp only [mul_sub,Finset.sum_sub_distrib]
  field_simp
  ring
end MWZ.Tilt
