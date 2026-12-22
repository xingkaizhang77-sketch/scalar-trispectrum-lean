module
public import MWZ.LinkGroup
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Late

def startA (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Option Bool × Option Bool, (Pick.a z.1 z.2).start w M B (mom i j k l) q

def outA (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) : V :=
  rootsA w (H S q i j) (H S (!q) k l) (lineD M (i+j))

theorem classA {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) (q : Bool) (i j k l : Vec)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    (hij : 0 < mag (i+j)) :
    Has w (startA w M (f 0) q i j k l) (fun t => overall M i j k l *
      tr (outA w M (physical M X w.ha) q i j k l) t) := by
  let S := Late.physical M X w.ha
  have ha := w.ha
  let J : (Option Bool × Option Bool) → KernelF 2 := fun z => rhsA M (mom i j k l) q z.1 z.2
  have e : startA w M (f 0) q i j k l = overall M i j k l *
      Window.sk (window w) (pathA (H S q i j) (H S (!q) k l) (lineD M (i+j))) := by
    apply collapse J
    · intro z
      have r := diagramA h w (mom i j k l) q z.1 z.2 hij
      exact ⟨r.equality,r.terms⟩
    intro a t ht
    have r (j : Fin 2) := point ht j
    calc
      _ = (∑ x, lightPair M i j q x (a 0) (t 0)) *
          (∑ y, lightPair M k l (!q) y (a 1) (t 1)) *
          ph (a 0) *
          ph (a 1) *
          lineD M (i+j) (a 0) (t 0) (a 1) (t 1) := by
        simp only [J,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp only [rhsA,mom,ins,lightPair,ph,prop,Dline,lineD]
        
        ring
      _ = _ := by
        rw [match2 M X ha i j hi hj q (a 0) (t 0) (r 0),
            match2 M X ha k l hk hl (!q) (a 1) (t 1) (r 1)]
        unfold pathA overall
        ring
  rw [e]
  have z := okA M w (cH S q i j) (cH S (!q) k l) hij
  exact (rootA (symD M (i+j)) z).smul _

def startB (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Option Bool × Bool, (Pick.b z.1 z.2).start w M B (mom i j k l) q

def outB (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) : V :=
  rootsB w (H S q i j) (U S k) (F S (!q) l) (lineD M (i+j)) (lineD M l)

theorem classB {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) (q : Bool) (i j k l : Vec)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    (hij : 0 < mag (i+j)) :
    Has w (startB w M (f 0) q i j k l) (fun t => overall M i j k l *
      tr (outB w M (physical M X w.ha) q i j k l) t) := by
  let S := Late.physical M X w.ha
  have ha := w.ha
  let J : (Option Bool × Bool) → KernelF 3 := fun z => rhsB M (mom i j k l) q z.1 z.2
  have e : startB w M (f 0) q i j k l = overall M i j k l *
      Window.sk (window w) (pathB (H S q i j) (U S k) (F S (!q) l) (lineD M (i+j)) (lineD M l)) := by
    apply collapse J
    · intro z
      have r := diagramB h w (mom i j k l) q z.1 z.2 ⟨hij,hl⟩
      exact ⟨r.equality,r.terms⟩
    intro a t ht
    have r (j : Fin 3) := point ht j
    calc
      _ = (∑ x, lightPair M i j q x (a 0) (t 0)) *
          current1 M k (a 1) (t 1) *
          (∑ y, light1 M l (!q) y (a 2) (t 2)) *
          ph (a 0) *
          ph (a 1) *
          ph (a 2) *
          lineD M (i+j) (a 0) (t 0) (a 1) (t 1) *
          lineD M l (a 1) (t 1) (a 2) (t 2) := by
        simp only [J,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp only [rhsB,mom,ins,lightPair,current1,light1,ph,prop,Dline,lineD]
        
        ring
      _ = _ := by
        rw [match2 M X ha i j hi hj q (a 0) (t 0) (r 0),
            matchU M X ha k hk (a 1) (t 1) (r 1),
            match1 M X ha l hl (!q) (a 2) (t 2) (r 2)]
        unfold pathB overall
        ring
  rw [e]
  have z := okB M w (cH S q i j) (cU S k) (cF S (!q) l) hij hl
  exact (rootB (symD M (i+j)) (symD M l) z).smul _

def startC (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Bool × Bool, (Pick.c z.1 z.2 false).start w M B (mom i j k l) q

def outC (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) : V :=
  rootsC w (F S q j) (U S i) (U S k) (F S (!q) l) (lineD M j) (lineD M (i+j)) (lineD M l)

theorem classC {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) (q : Bool) (i j k l : Vec)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    (hij : 0 < mag (i+j)) :
    Has w (startC w M (f 0) q i j k l) (fun t => overall M i j k l *
      tr (outC w M (physical M X w.ha) q i j k l) t) := by
  let S := Late.physical M X w.ha
  have ha := w.ha
  let J : (Bool × Bool) → KernelF 4 := fun z => rhsC M (mom i j k l) q z.1 z.2 false
  have e : startC w M (f 0) q i j k l = overall M i j k l *
      Window.sk (window w) (pathC (F S q j) (U S i) (U S k) (F S (!q) l) (lineD M j) (lineD M (i+j)) (lineD M l)) := by
    apply collapse J
    · intro z
      have r := diagramC h w (mom i j k l) q z.1 z.2 false ⟨hij,hj,hl,by simp⟩
      exact ⟨r.equality,r.terms⟩
    intro a t ht
    have r (j : Fin 4) := point ht j
    calc
      _ = (∑ x, light1 M j q x (a 2) (t 2)) *
          current1 M i (a 0) (t 0) *
          current1 M k (a 1) (t 1) *
          (∑ y, light1 M l (!q) y (a 3) (t 3)) *
          ph (a 2) *
          ph (a 0) *
          ph (a 1) *
          ph (a 3) *
          lineD M j (a 2) (t 2) (a 0) (t 0) *
          lineD M (i+j) (a 0) (t 0) (a 1) (t 1) *
          lineD M l (a 1) (t 1) (a 3) (t 3) := by
        simp only [J,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp only [rhsC,mom,ins,light1,current1,ph,prop,Dline,lineD,Bool.false_eq_true,ite_false,add_zero]
        rw [Dyson.swap_line (BD.Schlafli.mode (mag j) M.m) (t 0) (t 2) (a 0) (a 2)]
        ring
      _ = _ := by
        rw [match1 M X ha j hj q (a 2) (t 2) (r 2),
            matchU M X ha i hi (a 0) (t 0) (r 0),
            matchU M X ha k hk (a 1) (t 1) (r 1),
            match1 M X ha l hl (!q) (a 3) (t 3) (r 3)]
        unfold pathC overall
        ring
  rw [e]
  have z := okC M w (cF S q j) (cU S i) (cU S k) (cF S (!q) l) hj hij hl
  exact (rootC (symD M j) (symD M (i+j)) (symD M l) z).smul _

def startD (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Bool, (Pick.d z).start w M B (mom i j k l) q

def outD (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) : V :=
  rootsA w (T S q i j k) (F S (!q) l) (lineD M l)

theorem classD {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) (q : Bool) (i j k l : Vec)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    :
    Has w (startD w M (f 0) q i j k l) (fun t => overall M i j k l *
      tr (outD w M (physical M X w.ha) q i j k l) t) := by
  let S := Late.physical M X w.ha
  have ha := w.ha
  let J : (Bool) → KernelF 2 := fun z => rhsD M (mom i j k l) q z
  have e : startD w M (f 0) q i j k l = overall M i j k l *
      Window.sk (window w) (pathA (T S q i j k) (F S (!q) l) (lineD M l)) := by
    apply collapse J
    · intro z
      have r := diagramD h w (mom i j k l) q z hl
      exact ⟨r.equality,r.terms⟩
    intro a t ht
    have r (j : Fin 2) := point ht j
    calc
      _ = lightTriple M i j k q (a 0) (t 0) *
          (∑ y, light1 M l (!q) y (a 1) (t 1)) *
          ph (a 0) *
          ph (a 1) *
          lineD M l (a 0) (t 0) (a 1) (t 1) := by
        simp only [J,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y _
        simp only [rhsD,mom,ins,lightTriple,light1,ph,prop,Dline,lineD]
        
        ring
      _ = _ := by
        rw [match3 M X ha i j k hi hj hk q (a 0) (t 0) (r 0),
            match1 M X ha l hl (!q) (a 1) (t 1) (r 1)]
        unfold pathA overall
        ring
  rw [e]
  have z := okA M w (cT S q i j k) (cF S (!q) l) hl
  exact (rootA (symD M l) z).smul _

def startE (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Bool × Bool × Bool, (Pick.e z.1 z.2.1 z.2.2).start w M B (mom i j k l) q

def outE (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) : V :=
  rootsE w (F S q k) (G S i j) (F S (!q) l) (lineD M k) (lineD M l)

theorem classE {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs) (q : Bool) (i j k l : Vec)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    :
    Has w (startE w M (f 0) q i j k l) (fun t => overall M i j k l *
      tr (outE w M (physical M X w.ha) q i j k l) t) := by
  let S := Late.physical M X w.ha
  have ha := w.ha
  let J : (Bool × Bool × Bool) → KernelF 3 := fun z => rhsE M (mom i j k l) q z.1 z.2.1 z.2.2
  have e : startE w M (f 0) q i j k l = overall M i j k l *
      Window.sk (window w) (pathE (F S q k) (G S i j) (F S (!q) l) (lineD M k) (lineD M l)) := by
    apply collapse J
    · intro z
      have r := diagramE h w (mom i j k l) q z.1 z.2.1 z.2.2 ⟨hk,hl⟩
      exact ⟨r.equality,r.terms⟩
    intro a t ht
    have r (j : Fin 3) := point ht j
    calc
      _ = (∑ v, light1 M l (!q) v (a 2) (t 2)) *
          (∑ y, light1 M k q y (a 1) (t 1)) *
          (∑ x, neutral2 M i j x (a 0) (t 0)) *
          ph (a 1) *
          ph (a 0) *
          ph (a 2) *
          lineD M k (a 1) (t 1) (a 0) (t 0) *
          lineD M l (a 0) (t 0) (a 2) (t 2) := by
        simp only [J,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro v _
        simp only [rhsE,mom,ins,light1,neutral2,ph,prop,Dline,lineD]
        rw [Dyson.swap_line (BD.Schlafli.mode (mag k) M.m) (t 0) (t 1) (a 0) (a 1)]
        ring
      _ = _ := by
        rw [match1 M X ha k hk q (a 1) (t 1) (r 1),
            matchG M X ha i j hi hj (a 0) (t 0) (r 0),
            match1 M X ha l hl (!q) (a 2) (t 2) (r 2)]
        unfold pathE overall
        ring
  rw [e]
  have z := okE M w (cF S q k) (cG S i j) (cF S (!q) l) hk hl
  exact (rootE (symD M k) (symD M l) z).smul _
end MWZ.Link
