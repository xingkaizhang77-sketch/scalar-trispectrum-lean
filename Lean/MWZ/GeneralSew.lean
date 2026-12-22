module
public import MWZ.GeneralSewPath

/-! Sew independently evaluated hard arms. Keep the two equal and the two
opposite power labels separate. The equal labels need only bounded soft
phases, and the opposite labels permit either ordering at equal hard scales. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralSew
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Spectrum

def Converges (p : Model) (j : Vec) (A : ℝ → Bool → Block) : Prop :=
  ∀ q a u, Tendsto (fun s => A s q a (index p.m u)) pos0
    (𝓝 (Moving.out p j q a (index p.m u)))

def Agrees (j l : Vec) (flip : ℝ → Bool) : Prop :=
  mag j ≠ mag l → ∀ᶠ s in pos0, flip s = decide (mag l < mag j)

def sum (p : Model) (A B : ℝ → Bool → Block) (flip : ℝ → Bool) (s : ℝ) : ℂ :=
  ∑ q : Bool, tensor (weighted s p.m (A s q)) (weighted s p.m (B s (!q))) (flip s)

variable {p : Model} {j l : Vec} {A B : ℝ → Bool → Block} {flip : ℝ → Bool}

lemma agrees {X : ℝ → Mom}
    (h₁ : Tendsto (fun s => mag (X s 0)) pos0 (𝓝 (mag j)))
    (h₂ : Tendsto (fun s => mag (X s 1)) pos0 (𝓝 (mag j)))
    (h₃ : Tendsto (fun s => mag (X s 2)) pos0 (𝓝 (mag l)))
    (h₄ : Tendsto (fun s => mag (X s 3)) pos0 (𝓝 (mag l))) :
    Agrees j l (fun s => flipAt (X s)) := by
  intro ne
  rcases ne.lt_or_gt with lt | gt
  · filter_upwards [(h₁.add h₂).eventually_lt (h₃.add h₄) (add_lt_add lt lt)] with s hs
    simp only [flipAt,not_lt.mpr hs.le,not_lt.mpr lt.le]
  · filter_upwards [(h₃.add h₄).eventually_lt (h₁.add h₂) (add_lt_add gt gt)] with s hs
    simp only [flipAt,hs,gt]

lemma diagonal (hA : Converges p j A) (hB : Converges p l B) (q u : Bool) :
    Tendsto (fun s => joinedAt s p.m u (A s q) (B s (!q)) -
      joinedAt s p.m u (out p j q) (out p l (!q))) pos0 (𝓝 0) := by
  have L := (hA q true u).add (hA q false u)
  have R := (hB (!q) true u).add (hB (!q) false u)
  have v := (((L.mul R).sub_const (sumAt (index p.m u) (out p j q) *
    sumAt (index p.m u) (out p l (!q)))).norm).const_mul
      (‖amp 1 p.m true u‖ * ‖amp 1 p.m false u‖)
  dsimp only [sumAt] at v
  rw [sub_self,norm_zero,mul_zero] at v
  apply squeeze_zero_norm' _ v
  exact .of_forall fun s => by
    rw [joinedAt,joinedAt,← mul_sub,norm_mul,norm_mul,Branch.norm_amp s,Branch.norm_amp s]
    exact le_rfl

lemma opposite (hA : Converges p j A) (hB : Converges p l B) (flip : ℝ → Bool)
    (q u : Bool) :
    Tendsto (fun s => tensor (column 1 p.m u (A s q))
        (column 1 p.m (!u) (B s (!q))) (flip s) -
      tensor (column 1 p.m u (out p j q)) (column 1 p.m (!u) (out p l (!q))) (flip s))
      pos0 (𝓝 0) := by
  have fixed (f : Bool) :
      Tendsto (fun s => tensor (column 1 p.m u (A s q)) (column 1 p.m (!u) (B s (!q))) f)
        pos0 (𝓝 (tensor (column 1 p.m u (out p j q)) (column 1 p.m (!u) (out p l (!q))) f)) := by
    cases f <;> simp only [tensor,column,Bool.false_eq_true,ite_true,ite_false]
    · exact tendsto_finsetSum Finset.univ fun b _ =>
        ((hA q (!b) u).const_mul _).mul
        (((hB (!q) true (!u)).const_mul _).add ((hB (!q) false (!u)).const_mul _))
    · exact tendsto_finsetSum Finset.univ fun b _ =>
        (((hA q true u).const_mul _).add ((hA q false u).const_mul _)).mul
        ((hB (!q) b (!u)).const_mul _)
  have diff (f : Bool) := (fixed f).sub_const (tensor (column 1 p.m u (out p j q))
    (column 1 p.m (!u) (out p l (!q))) f)
  simp only [sub_self] at diff
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (diff true) ε hε,
    Metric.tendsto_nhds.mp (diff false) ε hε] with s t f
  cases flip s
  · exact f
  · exact t

lemma local_pair (hA : Converges p j A) (hB : Converges p l B) (flip : ℝ → Bool) (q : Bool) :
    Tendsto (fun s => Local.products p.m (A s q) (B s (!q)) (flip s) -
      Local.products p.m (out p j q) (out p l (!q)) (flip s)) pos0 (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun u _ => opposite hA hB flip q u
  simp only [Finset.sum_sub_distrib,Finset.sum_const_zero] at t
  exact t

lemma orientation (hA : Converges p j A) (hB : Converges p l B) (flip : ℝ → Bool) (q : Bool) :
    Tendsto (fun s => tensor (weighted s p.m (A s q)) (weighted s p.m (B s (!q))) (flip s) -
      tensor (answer p s j q) (answer p s l (!q)) (flip s)) pos0 (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun u _ => diagonal hA hB q u
  simp only [Finset.sum_sub_distrib,Finset.sum_const_zero] at t
  have d := t.add (local_pair hA hB flip q)
  rw [add_zero] at d
  apply d.congr
  intro s
  simp only [answer,Local.labels]
  ring

lemma equal_order (p : Model) (eq : mag j = mag l) (s : ℝ) (f : Bool) :
    (∑ q : Bool, tensor (answer p s j q) (answer p s l (!q)) f) = foldedValue p j l s := by
  have e : answer p s j = answer p s l := by
    suffices h : out p j = out p l by funext q; simp only [answer,h]
    funext q a v
    simp only [out,eq]
  have swap' (X Y : Data) : tensor X Y true = tensor Y X false := Split.swap Y X false
  cases f <;> simp only [foldedValue,e,eq,lt_self_iff_false,decide_false,Fintype.sum_bool,
    Bool.not_true,Bool.not_false,swap']
  exact add_comm _ _

theorem sew (hj : 0 < mag j) (hl : 0 < mag l) (ha : p.α ≠ 0)
    (hA : Converges p j A) (hB : Converges p l B) (hflip : Agrees j l flip) :
    Tendsto (fun s => sum p A B flip s - paper p j l s) pos0 (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun q _ => orientation hA hB flip q
  simp only [Finset.sum_sub_distrib,Finset.sum_const_zero] at t
  apply t.congr'
  have m : ∀ᶠ s in pos0, (∑ q : Bool, tensor (answer p s j q)
      (answer p s l (!q)) (flip s)) = foldedValue p j l s := by
    by_cases e : mag j = mag l
    · exact .of_forall fun s => equal_order p e s (flip s)
    filter_upwards [hflip e] with s hs
    rw [hs,foldedValue]
  filter_upwards [m,self_mem_nhdsWithin] with s h hs
  rw [h,Local.matched p j l hj hl ha hs,sum]

theorem moving {k₁ k₂ k₃ k₄ : ℝ → ℝ}
    (hj : 0 < mag j) (hl : 0 < mag l) (ha : p.α ≠ 0)
    (hA : Converges p j A) (hB : Converges p l B) (hflip : Agrees j l flip)
    (h₁ : Tendsto k₁ pos0 (𝓝 (mag j))) (h₂ : Tendsto k₂ pos0 (𝓝 (mag j)))
    (h₃ : Tendsto k₃ pos0 (𝓝 (mag l))) (h₄ : Tendsto k₄ pos0 (𝓝 (mag l))) :
    Tendsto (fun s => sum p A B flip s - (TeX.collapsedFinite p.α p.Λ p.c p.l p.m
      (k₁ s) (k₂ s) (k₃ s) (k₄ s) s : ℂ)) pos0 (𝓝 0) := by
  have d := (sew hj hl ha hA hB hflip).sub (printed_limit p hj hl h₁ h₂ h₃ h₄)
  rw [sub_zero] at d
  apply d.congr
  intro s
  unfold paper
  abel
end MWZ.GeneralSew
