module
public import MWZ.OrdersCTilt
public import MWZ.OrdersCHard
/-! Two independent time boundaries for Appendix C, including
the soft vertex on both frequency branches and the full hard mean. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Window MWZ.Spectrum Clock.Bulk.SK

theorem lower {m P : ℝ} (α d l y : ℝ) (hm : m ≠ 0) (hp : 0<P) :
    ∃ A, Proven (fun e w => BD.bothLower α d l m y e (-w.2/P) (-w.1/P)) A := by
  have r (j : ℂ) (hj : InIn.branch j) :
      (∃ B, Proven (fun e w => BD.branchLower l m j e (-w.2/P) (-w.1/P)) B) ∧
      (∃ C, Proven (fun e w => BD.dotBranchWindow α d l m j e (-w.2/P) (-w.1/P)) C) := by
    obtain ⟨_,h⟩ := Slit.split_lower l hm hp hj
    exact ⟨⟨_,h.scale (exp (j*Real.pi/4)/(2*BD.S))⟩,⟨_,((Slit.dot_read l hm hp hj).scale
      (BD.dotCoupling α d l m)).scale (exp (j*Real.pi/4)/(2*BD.S))⟩⟩
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := r (-I) (by unfold InIn.branch;tauto)
  obtain ⟨⟨_,c⟩,⟨_,f⟩⟩ := r I (by unfold InIn.branch;tauto)
  exact ⟨_,((a.scale (conj (BD.late (-y)))).sub (c.scale (BD.late y))).add
    ((b.scale (conj (BD.late (-y)))).sub (f.scale (BD.late y)))⟩

def branchC (J : AppendixC.Diagram) (D : Central.Data) (p : Model) (s y : ℝ) : Field := fun e w =>
  let P := (D.k+D.k)/s
  BD.bothLower p.α (1-p.c) p.l p.m y e (-w.2/P) (-w.1/P) * softAt (1/P) p.l y (-1) * I *
    mean (AppendixC.hardPart J p.α p.c p.l p.m y) e w

def fullC (J : AppendixC.Diagram) (D : Central.Data) (p : Model) (s : ℝ) : Field := fun e w =>
  let b := branchC J D p s (-p.m) e w + branchC J D p s p.m e w
  (squeezedNorm p.α p.Λ D.k D.k s:ℂ) / 2 * (b + conj b)

lemma sync_C (J : AppendixC.Diagram) (D : Central.Data) (p : Model) (s e q : ℝ) :
    fullC J D p s e (diagonal q) = AppendixC.kernels J p.α p.Λ p.c p.l p.m D.k D.k s e q := by
  simp only [fullC,branchC,mean_eq,AppendixC.kernels,AppendixC.branch,orientations]
  simp only [diagonal,neg_neg]

theorem all_C (J : AppendixC.Diagram) (D : Central.Data) {p : Model} {s : ℝ}
    (ha : p.α≠0) (hs : 0<s) :
    Four (fullC J D p s) (SK.abel (AppendixC.kernels J p.α p.Λ p.c p.l p.m D.k D.k s)) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have z (y : ℝ) (hn : y≠0) (hy : y^2=p.m^2) : ∃ A, Proven (branchC J D p s y) A := by
    obtain ⟨_,u⟩ := lower p.α (1-p.c) p.l y hm (div_pos (add_pos D.hk D.hk) hs)
    obtain ⟨_,v⟩ := CPair.hard J p.c p.l ha hn hy
    exact ⟨_,((u.mul (fixed (softAt (1/((D.k+D.k)/s)) p.l y (-1)))).mul (fixed I)).mul v.result⟩
  obtain ⟨_,a⟩ := z (-p.m) (neg_ne_zero.mpr hm) (neg_sq _)
  obtain ⟨_,b⟩ := z p.m hm rfl
  have q := a.add b
  exact agreement ((q.add (Sector.bar q)).scale _) (sync_C J D p s)
end MWZ.Orders.Windowed
