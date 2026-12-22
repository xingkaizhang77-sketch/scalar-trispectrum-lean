module
public import Clock.RoutedSK
public import Clock.MomentBounds
/-! A finite-cutoff equation for the actual normalized mixed insertion.
It does not use saddle localization or discard the initial surface. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

variable (l m p q : ℝ) {r : ℝ} (L : ∀ n : ℝ, Kernel r (Δ (-(n*m)))) (c : Cutoffs)

def path : Family l m p q r := fun n => extract (n*l) p q (L n) c
def initial (n : ℝ) :=
  boundaryAt (n*l) p q (plus (n*l) p q (L n) c) c.a -
  boundaryAt (n*l) p q (minus (n*l) p q (L n) c) c.a
def remainder (n : ℝ) :=
  let M := moment (path l m p q L c)
  error p q r l m (M 2 n) (M 3 n) (n*M 2 n) (M 4 n-(l-m:ℝ)*n*M 3 n)
def contact (n : ℝ) :=
  (fp (n*l-n*m) (three r p q) (-I) (-c.b) (-c.a) -
    fp (n*l-n*m) (three r p q) I (-c.b) (-c.a))/((r:ℂ)*p*q)

theorem edge_eq (n : ℝ) :
    path l m p q L c n Sample.edge = 4*((p:ℂ)*q*r)^2*
      (initial l m p q L c n - upper (n*l) p q (L n) c.a c.ha c.b) := by
  rw [upper,dite_eq_left c.hb]
  let A := plus (n*l) p q (L n) c
  let B := minus (n*l) p q (L n) c
  let b := boundaryAt (n*l) p q (r := r) (m := -(n*m))
  change 8*((p:ℂ)*q*r)^2*((b B c.b-b B c.a)/2-(b A c.b-b A c.a)/2) =
    4*((p:ℂ)*q*r)^2*((b A c.a-b B c.a)-(b A c.b-b B c.b))
  ring

/-- Exact identity for one leg of (B.14), including both surface terms.
No division by an amplitude or limit hypothesis occurs. -/
theorem response_finite (hs : p+q+r=1) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (n : ℝ) :
    (den l m r:ℂ)*n*integral (n*l) p q (L n) c =
      2*I*(1-(r:ℂ))*contact l m p q (r := r) c n - 2*remainder l m p q L c n -
      16*((p:ℂ)+q)*((p:ℂ)*q*r)^2*(initial l m p q L c n -
        upper (n*l) p q (L n) c.a c.ha c.b) := by
  have h := finite_balance (path l m p q L c) n hs
  have e : path l m p q L c n Sample.Q = contact l m p q (r := r) c n := by
    unfold contact
    rw [sub_eq_add_neg]
    exact direct_eq (n*l) p q (L n) c hs hp hq hr
  rw [edge_eq,e] at h
  rw [integral_eq]
  unfold remainder
  unfold slopeValue at h
  change (den l m r:ℂ)*n*(-2*I*path l m p q L c n Sample.Y) = _
  linear_combination -2*h

end Clock.Bulk.SK
