module
public import MWZ.LinkCollect
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {w : Cutoffs} {t : ℝ}
lemma capB (ht : inside w t) : (cap w t).b = t := by simp [cap,ht.neg]
lemma tip (ht : inside w t) : inside (cap w t) t := ⟨ht.1, (capB ht).ge⟩

lemma fits (M : Model) (X : Late.Legs) (w : Cutoffs) (i j : Vec) (h : i ∈ X.used)
    (e : mag i = mag j) : Fits M (physical M X w.ha) i j := by
  have a : X.route i = mag j := (X.exact i h).trans e
  refine ⟨a ▸ X.pos i,?_,?_⟩
  · change BD.Schlafli.mode (X.route i) M.m = BD.Schlafli.mode (mag j) M.m
    rw [a]
  · change (fun t => I * conj (BD.Schlafli.mode (X.route i) M.m t)) =
      (fun t => I * conj (BD.Schlafli.mode (mag j) M.m t))
    rw [a]
lemma sameMag {i j : Vec} (e : i+j=0) : mag i = mag j := by
  rw [eq_neg_of_add_eq_zero_left e]; simp [mag,scalar]
lemma lineEq (M : Model) (i j : Vec) (e : i+j=0) : lineD M i = lineD M j := by
  unfold lineD; rw [sameMag e]

lemma tip1 {M : Model} {S : Setup} {p : Vec} (ht : inside w t)
    (hp : Fits M S (p) (p))
    (ha : S.a = w.a) (z b : Bool) :
    L1 S z p b t = J1 (cap w t) M S z p b t := by
  have h := (read1 (w := cap w t) hp ha z).2 b t (tip ht)
  rw [capB ht] at h
  exact h

lemma tip2 {M : Model} {S : Setup} {p q : Vec} (ht : inside w t)
    (hp : Fits M S (p) (p))
    (hq : Fits M S (q) (q))
    (hpq : Fits M S (p+q) (p+q))
    (ha : S.a = w.a) (z b : Bool) :
    L2 S z p q b t = J2 (cap w t) M S z p q b t := by
  have h := (read2 (w := cap w t) hp hq hpq ha z).2 b t (tip ht)
  rw [capB ht] at h
  exact h

lemma tip3 {M : Model} {S : Setup} {p q r s : Vec} (ht : inside w t)
    (hp : Fits M S (p) (p))
    (hq : Fits M S (q) (q))
    (hr : Fits M S (r) (r))
    (hpq : Fits M S (p+q) (p+q))
    (hpr : Fits M S (p+r) (p+r))
    (hqr : Fits M S (q+r) (q+r))
    (hpqr : Fits M S (p+q+r) s)
    (ha : S.a = w.a) (z b : Bool) :
    L3 S z p q r b t = J3 (cap w t) M S z p q r s b t := by
  have h := (read3 (w := cap w t) hp hq hr hpq hpr hqr hpqr ha z).2 b t (tip ht)
  rw [capB ht] at h
  exact h

def siteJ (w : Cutoffs) (M : Model) (S : Setup) (p q r s : Vec) (b : Bool) (t : ℝ) :=
  F S false p b t * J3 (cap w t) M S true q r s p b t +
  F S true p b t * J3 (cap w t) M S false q r s p b t +
  F S false q b t * J3 (cap w t) M S true p r s q b t +
  F S true q b t * J3 (cap w t) M S false p r s q b t +
  F S false r b t * J3 (cap w t) M S true p q s r b t +
  F S true r b t * J3 (cap w t) M S false p q s r b t +
  F S false s b t * J3 (cap w t) M S true p q r s b t +
  F S true s b t * J3 (cap w t) M S false p q r s b t +
  H S false p q b t * J2 (cap w t) M S true r s b t +
  H S true p q b t * J2 (cap w t) M S false r s b t +
  H S false p r b t * J2 (cap w t) M S true q s b t +
  H S true p r b t * J2 (cap w t) M S false q s b t +
  H S false p s b t * J2 (cap w t) M S true q r b t +
  H S true p s b t * J2 (cap w t) M S false q r b t +
  H S false q r b t * J2 (cap w t) M S true p s b t +
  H S true q r b t * J2 (cap w t) M S false p s b t +
  H S false q s b t * J2 (cap w t) M S true p r b t +
  H S true q s b t * J2 (cap w t) M S false p r b t +
  H S false r s b t * J2 (cap w t) M S true p q b t +
  H S true r s b t * J2 (cap w t) M S false p q b t +
  T S false p q r b t * J1 (cap w t) M S true s b t +
  T S true p q r b t * J1 (cap w t) M S false s b t +
  T S false p q s b t * J1 (cap w t) M S true r b t +
  T S true p q s b t * J1 (cap w t) M S false r b t +
  T S false p r s b t * J1 (cap w t) M S true q b t +
  T S true p r s b t * J1 (cap w t) M S false q b t +
  T S false q r s b t * J1 (cap w t) M S true p b t +
  T S true q r s b t * J1 (cap w t) M S false p b t +
  U S p b t * J1 (cap w t) M S true q b t * J2 (cap w t) M S false r s b t +
  U S p b t * J1 (cap w t) M S false q b t * J2 (cap w t) M S true r s b t +
  U S p b t * J1 (cap w t) M S true r b t * J2 (cap w t) M S false q s b t +
  U S p b t * J1 (cap w t) M S false r b t * J2 (cap w t) M S true q s b t +
  U S p b t * J1 (cap w t) M S true s b t * J2 (cap w t) M S false q r b t +
  U S p b t * J1 (cap w t) M S false s b t * J2 (cap w t) M S true q r b t +
  U S q b t * J1 (cap w t) M S true p b t * J2 (cap w t) M S false r s b t +
  U S q b t * J1 (cap w t) M S false p b t * J2 (cap w t) M S true r s b t +
  U S q b t * J1 (cap w t) M S true r b t * J2 (cap w t) M S false p s b t +
  U S q b t * J1 (cap w t) M S false r b t * J2 (cap w t) M S true p s b t +
  U S q b t * J1 (cap w t) M S true s b t * J2 (cap w t) M S false p r b t +
  U S q b t * J1 (cap w t) M S false s b t * J2 (cap w t) M S true p r b t +
  U S r b t * J1 (cap w t) M S true p b t * J2 (cap w t) M S false q s b t +
  U S r b t * J1 (cap w t) M S false p b t * J2 (cap w t) M S true q s b t +
  U S r b t * J1 (cap w t) M S true q b t * J2 (cap w t) M S false p s b t +
  U S r b t * J1 (cap w t) M S false q b t * J2 (cap w t) M S true p s b t +
  U S r b t * J1 (cap w t) M S true s b t * J2 (cap w t) M S false p q b t +
  U S r b t * J1 (cap w t) M S false s b t * J2 (cap w t) M S true p q b t +
  U S s b t * J1 (cap w t) M S true p b t * J2 (cap w t) M S false q r b t +
  U S s b t * J1 (cap w t) M S false p b t * J2 (cap w t) M S true q r b t +
  U S s b t * J1 (cap w t) M S true q b t * J2 (cap w t) M S false p r b t +
  U S s b t * J1 (cap w t) M S false q b t * J2 (cap w t) M S true p r b t +
  U S s b t * J1 (cap w t) M S true r b t * J2 (cap w t) M S false p q b t +
  U S s b t * J1 (cap w t) M S false r b t * J2 (cap w t) M S true p q b t +
  G S p q b t * J1 (cap w t) M S true r b t * J1 (cap w t) M S false s b t +
  G S p q b t * J1 (cap w t) M S false r b t * J1 (cap w t) M S true s b t +
  G S p r b t * J1 (cap w t) M S true q b t * J1 (cap w t) M S false s b t +
  G S p r b t * J1 (cap w t) M S false q b t * J1 (cap w t) M S true s b t +
  G S p s b t * J1 (cap w t) M S true q b t * J1 (cap w t) M S false r b t +
  G S p s b t * J1 (cap w t) M S false q b t * J1 (cap w t) M S true r b t +
  G S q r b t * J1 (cap w t) M S true p b t * J1 (cap w t) M S false s b t +
  G S q r b t * J1 (cap w t) M S false p b t * J1 (cap w t) M S true s b t +
  G S q s b t * J1 (cap w t) M S true p b t * J1 (cap w t) M S false r b t +
  G S q s b t * J1 (cap w t) M S false p b t * J1 (cap w t) M S true r b t +
  G S r s b t * J1 (cap w t) M S true p b t * J1 (cap w t) M S false q b t +
  G S r s b t * J1 (cap w t) M S false p b t * J1 (cap w t) M S true q b t
theorem tips (M : Model) (X : Late.Legs) (b : Bool) (ht : inside w t) :
    sites (physical M X w.ha) X.p X.q X.r X.s b t =
    siteJ w M (physical M X w.ha) X.p X.q X.r X.s b t := by
  have ha : (physical M X w.ha).a = w.a := rfl
  have fp := fits M X w (X.p) (X.p)
    (by simp [Late.Legs.used]) rfl
  have rp := tip1 ht fp ha
  have fq := fits M X w (X.q) (X.q)
    (by simp [Late.Legs.used]) rfl
  have rq := tip1 ht fq ha
  have fr := fits M X w (X.r) (X.r)
    (by simp [Late.Legs.used]) rfl
  have rr := tip1 ht fr ha
  have fs := fits M X w (X.s) (X.s)
    (by simp [Late.Legs.used]) rfl
  have rs := tip1 ht fs ha
  have fpq := fits M X w (X.p+X.q) (X.p+X.q)
    (by simp [Late.Legs.used]) rfl
  have rpq := tip2 ht fp fq fpq ha
  have fpr := fits M X w (X.p+X.r) (X.p+X.r)
    (by simp [Late.Legs.used]) rfl
  have rpr := tip2 ht fp fr fpr ha
  have fps := fits M X w (X.p+X.s) (X.p+X.s)
    (by simp [Late.Legs.used]) rfl
  have rps := tip2 ht fp fs fps ha
  have fqr := fits M X w (X.q+X.r) (X.q+X.r)
    (by simp [Late.Legs.used]) rfl
  have rqr := tip2 ht fq fr fqr ha
  have fqs := fits M X w (X.q+X.s) (X.q+X.s)
    (by simp [Late.Legs.used]) rfl
  have rqs := tip2 ht fq fs fqs ha
  have frs := fits M X w (X.r+X.s) (X.r+X.s)
    (by simp [Late.Legs.used]) rfl
  have rrs := tip2 ht fr fs frs ha
  have fpqr := fits M X w (X.p+X.q+X.r) X.s
    (by simp [Late.Legs.used]) (sameMag (by rw [show X.p+X.q+X.r+X.s = X.p+X.q+X.r+X.s by abel]; exact X.conservation))
  have rpqr := tip3 ht fp fq fr fpq fpr fqr fpqr ha
  have fpqs := fits M X w (X.p+X.q+X.s) X.r
    (by simp [Late.Legs.used]) (sameMag (by rw [show X.p+X.q+X.s+X.r = X.p+X.q+X.r+X.s by abel]; exact X.conservation))
  have rpqs := tip3 ht fp fq fs fpq fps fqs fpqs ha
  have fprs := fits M X w (X.p+X.r+X.s) X.q
    (by simp [Late.Legs.used]) (sameMag (by rw [show X.p+X.r+X.s+X.q = X.p+X.q+X.r+X.s by abel]; exact X.conservation))
  have rprs := tip3 ht fp fr fs fpr fps frs fprs ha
  have fqrs := fits M X w (X.q+X.r+X.s) X.p
    (by simp [Late.Legs.used]) (sameMag (by rw [show X.q+X.r+X.s+X.p = X.p+X.q+X.r+X.s by abel]; exact X.conservation))
  have rqrs := tip3 ht fq fr fs fqr fqs frs fqrs ha
  simp only [sites,siteJ,rp,rq,rr,rs,rpq,rpr,rps,rqr,rqs,rrs,rpqr,rpqs,rprs,rqrs]
end MWZ.Link

