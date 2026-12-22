module
public import MWZ.ExchangeSurfaceShift
/-! Physical order for the collapsed trees. At fixed nonzero soft
momentum first take the past and future time boundaries with positive
switching, then remove switching. The difference between the actual
tree and its reference is read in this order. The finite part of the
same reference is put back before sending momentum to zero. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Pure MWZ.Probe MWZ.Moving

variable {θ k r : ℝ} (h : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r) (b : Bool)

def atSurface (p : Model) (θ k r : ℝ) (b : Bool) (s e x : ℝ) :=
  remainder (surface x) θ p k r b s e

include h hk hr in
lemma all_shells :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ a : ℝ, 0≤a → a≤1/2 →
      ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖atSurface p θ k r b s a x - atSurface p θ k r b s a y‖ ≤ C*x^((1:ℝ)/192) := by
  let M := 192*12+1
  obtain ⟨A,n,f⟩ := ExchangeReal.six_late h p hk hr b
  obtain ⟨B,c,g⟩ := uniform_shift h p hk hr b M
  refine ⟨costBound M (A*2^23) B,cost_nonneg M (by positivity) c,?_⟩
  filter_upwards [f,g,Ioo_mem_nhdsGT one_pos] with s F G hs
  intro a ha ha' x y hy hyx hxy hx
  have X := closing (hy.trans_le hyx)
  have Y := closing hy
  have U : -1≤(surface x).b := by rw [X];linarith
  have J : (surface x).b≤(surface y).b := by rw [X,Y];linarith
  refine shell_stable (M:=M) rfl n c hs.1 hs.2.le hy hyx hxy hx
    (F:=remainder (surface x) θ p k r b s) (G:=remainder (surface y) θ p k r b s)
    ?_ ?_ ?_ a ha ha'
  · intro e he he'
    simpa only [remainder,leadingRay,ite_eq_right he.ne',X,neg_neg] using F _ _ U J e he he'
  · simpa only [Shiftable,X,neg_neg] using G _ U
  · simpa only [Shiftable,Y,neg_neg] using G _ (U.trans J)

def branchDamped (p : Model) (k r : ℝ) (b : Bool) (s e : ℝ) :=
  limUnder pos0 (fun x => switchedError (surface x) p k r b s e)

include h hk hr in
lemma damped_branch :
    ∀ᶠ s in pos0,
      (∀ᶠ e in pos0, Tendsto (fun x => switchedError (surface x) p k r b s e)
        pos0 (𝓝 (branchDamped p k r b s e))) ∧
      Tendsto (branchDamped p k r b s) pos0 (𝓝 (afterEnds p k r b s)) := by
  obtain ⟨C,n,f⟩ := all_shells h p hk hr b
  filter_upwards [f,switched_limit h p hk hr b,ExchangeReal.all_windows h p hk hr b,
    (release h p hk hr b).1] with s j w t zero
  let H := atSurface p θ k r b s
  have eq (e : ℝ) (he : 0<e) : H e = fun x => switchedError (surface x) p k r b s e := by
    funext x
    simp only [H,atSurface,remainder,leadingRay,ite_eq_right he.ne',switchedError,t _ _ he]
  have c (x : ℝ) (hx : 0<x) (hx' : x≤1) :
      Tendsto (fun e => H e x) pos0 (𝓝 (H 0 x)) := by
    apply (w (surface x) (by rw [closing hx];linarith)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he using (congrFun (eq e he) x).symm
  have u : Tendsto (H 0) pos0 (𝓝 (afterEnds p k r b s)) := by
    apply zero.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (w (surface x) (by rw [closing hx.1];linarith [hx.2])).limUnder_eq
  obtain ⟨d,m⟩ := retract H _ n (by norm_num : (0:ℝ)<1/192) u j c
  constructor
  · filter_upwards [d,self_mem_nhdsWithin] with e de he
    rw [eq e he] at de
    exact de
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [eq e he,branchDamped]

def damped (p : Model) (k r s e : ℝ) := limUnder pos0 (fun x => pastValue p k r s x e)
def residue (p : Model) (k r s : ℝ) := limUnder pos0 (damped p k r s)
def restoredTree (p : Model) (k r : ℝ) (n : ℕ) (s : ℝ) :=
  residue p k r s + Central.treeWave p (Geometry.quad k r 0) n s

structure OrderedEnds (p : Model) (k r : ℝ) : Prop where
  fixed : ∀ᶠ s in pos0,
    (∀ᶠ e in pos0,
      (∀ x : ℝ, 0<x → Tendsto (subtracted p k r s x e) atBot (𝓝 (pastValue p k r s x e))) ∧
      Tendsto (fun x => pastValue p k r s x e) pos0 (𝓝 (damped p k r s e))) ∧
    Tendsto (damped p k r s) pos0 (𝓝 (residue p k r s)) ∧
    residue p k r s = endValue p k r s ∧
    ∀ n, restoredTree p k r n s = reading p k r n s
  error : Tendsto (residue p k r) pos0 (𝓝 0)
  soft : ∀ n, Tendsto (fun s => restoredTree p k r n s -
    (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k r r s : ℂ)) pos0 (𝓝 0)

include hk hr in
theorem orderedEnds (ha : p.α ≠ 0) (hl : 0<p.l) : OrderedEnds p k r := by
  have j := restored p hk hr ha hl
  obtain ⟨u,v⟩ := j.realLimits
  have h₁ := Pure.allowed zero_lt_one (le_refl 1)
  have f := order p hk hr 1 h₁
  have l : ∀ᶠ s in pos0,
      (∀ᶠ e in pos0,
        (∀ x : ℝ, 0<x → Tendsto (subtracted p k r s x e) atBot (𝓝 (pastValue p k r s x e))) ∧
        Tendsto (fun x => pastValue p k r s x e) pos0 (𝓝 (damped p k r s e))) ∧
      Tendsto (damped p k r s) pos0 (𝓝 (endValue p k r s)) := by
    filter_upwards [u,(f true).1,(f false).1,damped_branch h₁ p hk hr true,
      damped_branch h₁ p hk hr false,self_mem_nhdsWithin] with s g a b y z hs
    let L := fun (e : ℝ) => branchDamped p k r true s e + branchDamped p k r false s e
    have i : ∀ᶠ e in pos0,
        (∀ x : ℝ, 0<x → Tendsto (subtracted p k r s x e) atBot (𝓝 (pastValue p k r s x e))) ∧
        Tendsto (fun x => pastValue p k r s x e) pos0 (𝓝 (L e)) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos,y.1,z.1] with e he d₁ d₂
      have t (x : ℝ) : Tendsto (subtracted p k r s x e) atBot
          (𝓝 (switchedError (surface x) p k r true s e +
            switchedError (surface x) p k r false s e)) := by
        obtain ⟨a₁,a₂⟩ := a.1 (surface x) e he.1 he.2.le
        obtain ⟨b₁,b₂⟩ := b.1 (surface x) e he.1 he.2.le
        exact ((a₁.sub a₂).add (b₁.sub b₂)).congr fun w => (parts p hk hr s x e w hs).symm
      refine ⟨fun x _ => ?_,(d₁.add d₂).congr fun x => (t x).limUnder_eq.symm⟩
      unfold pastValue
      rw [(t x).limUnder_eq]
      exact t x
    refine ⟨?_,?_⟩
    · filter_upwards [i] with e m
      unfold damped
      rw [m.2.limUnder_eq]
      exact m
    rw [g.2.2]
    exact (y.2.add z.2).congr' (i.mono fun _ m => m.2.limUnder_eq.symm)
  have eq : residue p k r =ᶠ[pos0] endValue p k r := l.mono fun _ m => m.2.limUnder_eq
  refine ⟨?_,v.congr' eq.symm,?_⟩
  · filter_upwards [l,eq] with s hs he
    rw [he]
    exact ⟨hs.1,hs.2,rfl,fun _ => by rw [restoredTree,reading,he]⟩
  intro n
  apply (j.soft n).congr'
  filter_upwards [eq] with s hs
  rw [reading,restoredTree,hs]

end MWZ.ExchangeDiff
