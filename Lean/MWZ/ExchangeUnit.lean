module
public import MWZ.ExchangeTail
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReference
open Clock.Bulk.SoftRetarded MWZ.Window MWZ.Window.Split MWZ.External MWZ.Triad
variable {p : Model} {P : Bool → Wave} {l m t : ℝ} {F G : Wave}

lemma phase4 {U : Wave} (l : ℝ) (a : quartic U) :
    quartic (fun t => Bulk.power (ix l) t * U t) := by
  have b : bounded (Bulk.power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp hx))]
    simp [ix]
  simpa only [one_mul] using b.mul a

lemma order₃ (l m : ℝ) :
    quartic (Fplus (k := 1) l - Fminus (k := 1) l - force₃ l m) := by
  have z : quartic (fun x => (x:ℂ)^5) := by
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with x hx
    rw [one_mul,norm_pow,norm_real,norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (by rw [Real.norm_eq_abs,abs_of_neg hx.2]; linarith [hx.1])
      (by decide)
  apply (phase4 (-l) ((light_order.const_mul_left I).sub (z.const_mul_left (χ₃ l m)))).congr_left
  intro x
  simp only [Fplus,Fminus,bareSource,SoftRetarded.source,diffLight,force₃,Pi.sub_apply]
  ring_nf
  rw [I_sq]
  ring

lemma tail_delta (l m : ℝ) (H : Vacuum 1 m) (hm : m ≠ 0) :
    quartic (fun x =>
      pastTail 1 l m H (-1) (by norm_num) x - pastTail 1 l m H 1 (by norm_num) x -
      (cubeSol l m).f x) := by
  have a := order₃ l m
  have d : quad (Fplus (k := 1) l - Fminus (k := 1) l) := by
    apply ((qP (k := 1) (m := m) l).sub (qM (k := 1) (m := m) l)).congr_left
    intro x
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  have e : quad (force₃ l m) := by simpa only [Pi.sub_apply,sub_sub_cancel] using d.sub (to_quad a)
  have r := (cubeSol l m).cf
  have f := (SoftRetarded.vacuumPart (k := 1) (m := m) l).cf
  apply (tail_quartic H.kernel hm a).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [tail_sub H.kernel hm ((rgP l).sub (rgM l)) r d e hx,
    match_tail H.kernel hm l e hx,pastTail,pastTail,
    ← tail_sub H.kernel hm ((rgP l).sub f) ((rgM l).sub f) (qP l) (qM l) hx,
    sub_sub_sub_cancel_right]

lemma raw_eq (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (ht : t<0) :
    centered p b t 1 = P b t - localTerm (-p.l) p.m I (extNorm 1) t := by
  have n : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  rw [centered_eq hp b ht one_pos]
  simp only [External.measured,External.removed,External.particular,rescale,
    SoftRetarded.dilation,softScale,ofReal_one,one_cpow,div_one,one_mul]
  field_simp

def unitVac (p : Model) : Vacuum 1 p.m :=
  BD.Schlafli.vacuum one_pos (Action.mu_pos p.principal).ne'

lemma ordered_unit (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) (ht : t<0) :
    Tendsto (fun w : Cutoffs => if b then plus (unitVac p).kernel w.a w.b
      (External.both p 1 true) (External.both p 1 false) t else
      minus (unitVac p).kernel w.a w.b (External.both p 1 true) (External.both p 1 false) t)
      endFilter (𝓝 (P b t)) := by
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have d : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  have H : 0 < mag (ray 1) := by rw [radial one_pos];norm_num
  have n : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  have j := (hp.actual (ray 1) H b t ht).div_const (pref p)
  simp only [radial one_pos,rescale,SoftRetarded.dilation,ofReal_one,one_cpow,one_mul,
    mul_div_cancel_left₀ _ n] at j
  apply j.congr'
  filter_upwards [a.eventually (eventually_le_atBot t),d.eventually (Ioo_mem_nhdsLT ht)] with w x y
  rw [ordered w p H b ⟨x,y.1.le⟩,mul_div_cancel_left₀ _ n]
  simp only [orderedAt,vacuumAt,unitVac]
  generalize hq : mag (ray 1) = q at H ⊢
  rw [radial one_pos] at hq
  subst q
  rfl

def residue (p : Model) := (p.c:ℂ)*χ₃ p.l p.m - (1-(p.c:ℂ))*χ 1 p.l p.m/3

theorem logarithm (hp : Physical p P) (ha : p.α ≠ 0) :
    quartic (fun x => ExchangeReference.both p 1 x -
      Bulk.power (ix (-p.l)) x * (x:ℂ)^3 * residue p) := by
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have d : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  have := path_limit.neBot
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨R,S,_,_,rfl,rfl,w⟩ := full_mixing p.l p.c id a d (unitVac p) hm
  have l := tail_delta p.l p.m (unitVac p) hm
  have q := (l.const_mul_left (p.c:ℂ)).add
    ((phase4 (-p.l) light_order).const_mul_left (I*(1-(p.c:ℂ))*χ 1 p.l p.m))
  apply q.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨f,g⟩ := w x hx
  have h := tendsto_nhds_unique (ordered_unit hp ha true hx) f
  have j := tendsto_nhds_unique (ordered_unit hp ha false hx) g
  rw [ExchangeReference.both,raw_eq hp ha true hx,raw_eq hp ha false hx,h,j]
  simp only [cubeSol,remnant,diffLight,residue]
  ring_nf
  rw [I_sq]
  ring

end MWZ.ExchangeReference
