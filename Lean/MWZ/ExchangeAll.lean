module
public import MWZ.ExchangeWeight
/-! Exact separate past-cutoff survival weights in the two arms.
Control the full minus leading propagator with both endpoints removed,
at fixed positive Abel parameter and on admissible joint paths. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Exchange
open MWZ.Window MWZ.Window.Late MWZ.Tilt
variable {n : ℕ} {s e A : ℝ} {p : Model}
def compare (p : Model) (s e : ℝ) (S : Ends n) (G : Split.Weight n) (i j : Fin n) (w : Cutoffs) :=
  segment w (switched S e G) i j (mode s p.m) - segment w (switched S e G) i j (approxMode s p.m)

lemma delta_eq (S : Ends n) (hs : 0<s) {G : Split.Weight n} (u : Regular G) (i j : Fin n) (w : Cutoffs) :
    let Y := fun t => survival S e t * delta p.m s G i j t
    Integrable Y (base (window w) n) ∧ compare p s e S G i j w = ∫ t, Y t ∂base (window w) n := by
  have T : Regular (switched S e G) := fun v a =>
    (show Continuous (survival S e) by have a := S.lc; have b := S.rc; unfold survival InIn.damping; fun_prop).continuousOn.mul (u v a)
  have m : delta p.m s (switched S e G) i j = fun t => survival S e t * delta p.m s G i j t := by
    funext t
    simp only [delta,switched,Finset.mul_sum,mul_assoc]
  simpa only [m,compare] using Late.finite (m := p.m) (i := i) (j := j) hs (Action.mu_pos p.principal).ne' T w

lemma estimate (S : Ends n) {G : Split.Weight n} (u : Regular G) (i j : Fin n)
    {C : ℝ → ℝ} (hs : 0<s) (he : 0<e) (c : 0 ≤ A)
    (v : ∀ t : Times n, ‖survival S e t‖ * C (Span.rad t) ≤ A / e^23)
    (y : ∀ L, 0<L → Major L p.m s (C L) G i j) :
    Bounded (A * size n * rate s e) (compare p s e S G i j) := by
  let Y := fun t => survival S e t * delta p.m s G i j t
  have b : ∀ᵐ t ∂base allTime n, ‖Y t‖ ≤ (A / e^23 * s^2) * ‖env t‖ := by
    filter_upwards [support n] with t ht
    have u' (r : Fin n) : t r ∈ Ico (-Span.rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t r)),ht r⟩
    have hp : 0 ≤ majorant (Span.rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    unfold Y; rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (y _ (Span.pos t) t u') (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (v t) (sq_nonneg s))
      ((cap_bound t ht).trans (le_abs_self _)) hp (by positivity)
  have k : Integrable (fun t : Times n => (A / e^23 * s^2) * ‖env t‖) (base allTime n) :=
    env_int.norm.const_mul _
  have t : Integrable Y (base allTime n) :=
    k.mono' (meas (fun w => (delta_eq S (e := e) (p := p) hs u i j w).1)) b
  refine (joint (fun w => (delta_eq S hs u i j w).2) t).mono ?_
  apply (integral_mono_ae t.norm k b).trans
  rw [integral_const_mul,Tilt.size,Tilt.rate]
  exact le_of_eq (by ring)

variable (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D)
def graph (k : Mom) (u : Wave) (e : ℝ) (q : Bool) (w : Cutoffs) : Pick → ℂ
  | .a x y => segment w (switched pair e (weightA p k q x y)) 0 1 u
  | .b x y => segment w (switched triple e (weightB p k q x y)) 0 1 u
  | .c x y false => segment w (switched quad e (weightC p k q x y)) 0 1 u
  | _ => 0

def channel (k : Mom) (u : Wave) (e : ℝ) (S : List Item) (w : Cutoffs) :=
  (S.map fun i => Exchange.graph p (i.reroute k) u e i.q w i.d).sum
def error (k : Mom) (s e : ℝ) (w : Cutoffs) :=
  Exchange.channel p k (mode s p.m) e collapsed w - Exchange.channel p k (approxMode s p.m) e collapsed w

include hd hD in
theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ s : ℝ, 0<s → ∀ k : Mom,
      HardBand d D k → k 0+k 1+(k 2+k 3)=0 → mag (k 0+k 1)=s →
      Bounded (C*rate s e) (Exchange.error p k s e) := by
  obtain ⟨R⟩ := available p
  obtain ⟨ma,mb,mc⟩ := costs R d D
  obtain ⟨A,a,f⟩ := Exchange.bound (ma.lift (show 17 ≤ 23 by decide))
  obtain ⟨B,b,g⟩ := Exchange.bound (mb.lift (show 20 ≤ 23 by decide))
  obtain ⟨C,c,h⟩ := Exchange.bound mc
  let Z := max (A*size 2) (max (B*size 3) (C*size 4))
  have z : 0 ≤ Z := (mul_nonneg a (size_pos _)).trans (le_max_left _ _)
  refine ⟨98*Z,by positivity,?_⟩
  intro e he he' s hs k band mom eq
  have m := rate_pos s he
  have u (i : Item) (hi : i ∈ collapsed) :
      Bounded (Z*rate s e) (fun w => Exchange.graph p (i.reroute k) (mode s p.m) e i.q w i.d -
        Exchange.graph p (i.reroute k) (approxMode s p.m) e i.q w i.d) := by
    have v := (permute (routes i hi).1 band mom eq).1
    have r := (routes i hi).2
    have l (L : ℝ) (hL : 0<L) := (R.inputs hL hd hD hs).2.2.2
    cases hj : i.d with
    | a x y =>
      exact (estimate pair (regA p _ i.q x y) 0 1 hs he a (f e he he' _ pair)
        (fun L t => (l L t).a _ v _ _ _)).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) m)
    | b x y =>
      exact (estimate triple (regB p _ i.q x y (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he b
        (g e he he' _ triple) (fun L t => (l L t).b _ v _ _ _)).mono
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) m)
    | c x y both =>
      cases both
      · exact (estimate quad (regC p _ i.q x y (hd.trans_le (v 1 (by decide)).1)
          (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he c (h e he he' _ quad)
            (fun L t => (l L t).c _ v _ _ _)).mono
              (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) m)
      · simp [hj,allowed] at r
    | _ => simp [hj,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      Bounded (S.length*(Z*rate s e)) (fun w => Exchange.channel p k (mode s p.m) e S w -
        Exchange.channel p k (approxMode s p.m) e S w) by
    have r := this collapsed (by rfl)
    rw [sizes.1,Nat.cast_ofNat,← mul_assoc] at r
    exact r
  intro S sub
  induction S with
  | nil =>
    refine ⟨by simp [Exchange.channel],0,?_,by simp⟩
    exact tendsto_const_nhds.congr' (.of_forall fun v => by simp [sampled,Exchange.channel])
  | cons i S ih =>
    have a' := (u i (sub (List.mem_cons_self ..))).add (ih (fun _ v => sub (List.mem_cons_of_mem _ v)))
    simp only [Exchange.channel,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_sub_add_comm]
    rw [add_comm]
    exact a'

open MWZ.Spectrum
variable (K : ℝ → Mom) (E : ℝ → ℝ)
def released (s e : ℝ) := limUnder ends (sampled (Exchange.error p (K s) s e))

lemma valid (s : ℝ) (hs : 0<s) (e : ℝ) (he : 0<e) (he' : e ≤ 1)
    (b : HardBand d D (K s)) (m : K s 0+K s 1+(K s 2+K s 3)=0)
    (u : mag (K s 0+K s 1)=s) (hd : 0<d) (hD : 0<D) :
    Tendsto (sampled (Exchange.error p (K s) s e)) ends (𝓝 (Exchange.released p K s e)) := by
  obtain ⟨_,_,v⟩ := Exchange.uniform p hd hD
  obtain ⟨_,t,_⟩ := (v e he he' s hs _ b m u).joint
  unfold released
  rw [t.limUnder_eq]
  exact t

include hd hD in
theorem simultaneous (b : band d D K) (pos : ∀ᶠ s in pos0, 0<E s ∧ E s ≤ 1)
    (r : Tendsto (fun s => rate s (E s)) pos0 (𝓝 0)) :
    (∀ w : ℝ → Cutoffs, Tendsto (fun s => Exchange.error p (K s) s (E s) (w s)) pos0 (𝓝 0)) ∧
    Tendsto (fun s => Exchange.released p K s (E s)) pos0 (𝓝 0) := by
  obtain ⟨C,_,v⟩ := Exchange.uniform p hd hD
  have t := r.const_mul C
  rw [mul_zero] at t
  constructor
  · intro w
    apply squeeze_zero_norm' _ t
    filter_upwards [b,pos,self_mem_nhdsWithin] with s l e h
    exact (v _ e.1 e.2 _ h _ l.1 l.2.1 l.2.2).finite _
  · apply squeeze_zero_norm' _ t
    filter_upwards [b,pos,self_mem_nhdsWithin] with s l e h
    obtain ⟨_,g,u⟩ := (v _ e.1 e.2 _ h _ l.1 l.2.1 l.2.2).joint
    rwa [Exchange.released,g.limUnder_eq]

include hd hD in
theorem iterated (b : band d D K) :
    Tendsto (fun e => limUnder pos0 (fun s => Exchange.released p K s e)) pos0 (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he
  have t : Tendsto (fun s => rate s e) pos0 (𝓝 0) := by
    simpa only [Tilt.rate,id_eq,pos0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))).pow 2).div_const (e^23)
  exact (Exchange.simultaneous p hd hD K (fun _ => e) b (.of_forall fun _ => ⟨he.1,he.2.le⟩) t).2.limUnder_eq.symm

end MWZ.Exchange
