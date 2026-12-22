module
public import MWZ.LinkBox
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

abbrev KernelF (n : ℕ) := Signs n → Times n → ℂ
abbrev V := Bool → Wave
def op (w : Cutoffs) (f : V) := ∑ b : Bool, ∫ y, f b y ∂window w
def ok {n : ℕ} (w : Cutoffs) (f : KernelF n) := ∀ b, ContinuousOn (f b) (box w n)

variable {n : ℕ} {w : Cutoffs}
def sub (i : Fin (n+1)) (F : KernelF (n+1)) (b : Bool) (x : ℝ) : KernelF n :=
  fun s t => F (put i b s) (put i x t)
lemma ok.subset {F : KernelF (n+1)} (h : ok w F) (i : Fin (n+1)) (b : Bool)
    {x} (hx : inside w x) {w' : Cutoffs} (he : ∀ y, inside w' y → inside w y) :
    ok w' (sub i F b x) := by
  intro s
  apply (h (put i b s)).comp (f := put i x)
  · apply Continuous.continuousOn
    apply continuous_pi
    intro j
    by_cases e : j=i
    · subst j; simp [put]; exact continuous_const
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq e
    simpa [put] using (continuous_apply (A := fun _ : Fin n => ℝ) u)
  · intro t ht j _
    by_cases e : j=i
    · subst j; rw [put,Fin.insertNth_apply_same]; exact hx
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq e
    rw [put,Fin.insertNth_apply_succAbove]
    exact he _ (ht u trivial)
lemma ok.face {F : KernelF (n+1)} (h : ok w F) (i : Fin (n+1)) (b : Bool)
    {x} (hx : inside w x) : ok (cap w x) (sub i F b x) := by
  apply h.subset i b hx
  intro y hy
  exact ⟨hy.1,(show y ≤ x by simpa [cap,hx.neg] using hy.2).trans hx.2⟩

lemma sk_step {F : KernelF (n+1)} (h : ok w F) (i : Fin (n+1)) :
    Window.sk (window w) F = op w (fun b x => Window.sk (window w) (sub i F b x)) := by
  unfold Window.sk op
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have a (s : Signs n) := peel i (on_box (h (put i b s)))
  exact (Has.sum a).2

def sector (w : Cutoffs) (F : KernelF (n+1)) (i : Fin (n+1)) (x : ℝ) :=
  ∑ b : Bool, Window.sk (window (cap w x)) (sub i F b x)
theorem sk_latest {F : KernelF (n+1)} (h : ok w F) :
    Has w (Window.sk (window w) F) (fun x => ∑ i, sector w F i x) := by
  apply (Has.sum (fun s => latest (on_box (h s)))).congr
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i),Fintype.sum_prod_type]
  rfl

lemma op_scale (w : Cutoffs) (c : ℂ) (g : V) :
    op w (fun b t => c*g b t) = c * op w g := by
  simp only [op,integral_const_mul,Finset.mul_sum]
lemma op_congr {f g : V} (h : ∀ b t, inside w t → f b t = g b t) : op w f = op w g :=
  Finset.sum_congr rfl fun b _ => integral_congr_ae ((support w).mono (h b))
lemma sk_zero (F : KernelF 0) (w : Cutoffs) :
    Window.sk (window w) F = F default default := by
  simp [Window.sk,integral_unique,Window.base,Measure.real]
  congr 1 <;> exact Subsingleton.elim _ _
lemma sk_scale (w : Cutoffs) (c : ℂ) (f : KernelF n) :
    Window.sk (window w) (fun b t => c*f b t) = c * Window.sk (window w) f := by
  simp only [Window.sk,integral_const_mul,Finset.mul_sum]
lemma sk_dist {F G : KernelF n} (h : ok w F) (j : ok w G) :
    Window.sk (window w) (fun b t => F b t + G b t) = Window.sk (window w) F + Window.sk (window w) G := by
  unfold Window.sk
  simp only [integral_add (on_box (h _)) (on_box (j _)), Finset.sum_add_distrib]
end MWZ.Link
