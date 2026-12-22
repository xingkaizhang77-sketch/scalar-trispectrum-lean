module
public import MWZ.TraceSum
/-! The finite coefficient of an earlier ordered end. This is a limit of
the open end, not of its integral against the other hard pair. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q b : Bool) {a v : ℝ}

lemma value_eq (eq : mag i = mag j) (y : Bool) (a v : ℝ) :
    Flux.value p hi q y a v = Flux.value p hj q y a v := by
  let F (k : ℝ) (hk : 0 < k) :=
    let H := BD.Schlafli.vacuum hk (m := p.m) (Action.mu_pos p.principal).ne'
    let f := Split.source p k q y
    extNorm k * Flux.finite (Flux.field p q y k) H a (f true) (f false) v
  have h : ∀ r s : ℝ, ∀ hr : 0 < r, ∀ hs : 0 < s, r = s → F r hr = F s hs := by
    intro r s hr hs e
    subst s
    rfl
  exact h _ _ hi hj eq

theorem late (eq : mag i = mag j) (ha : a < 0) (hv : v^2=p.m^2) :
    Tendsto (finite p hi hj q b ha v) two (𝓝 (Flux.atStart p hj q a true v)) := by
  have n := nz p hv
  have h := (((contact_zero p j q b n).const_mul (plainCoef p)).add
    ((grad_zero p i j q b n).const_mul (gradCoef p q))).const_mul I
  have g := ((both p hj q b ha hv).add (both p hi q b ha hv)).const_mul (I * multiplier p)
  have r := h.sub g
  simp only [mul_zero,add_zero,zero_sub,value_eq p hi hj q eq] at r
  convert r using 1
  all_goals try rfl
  congr 1
  simp only [Flux.atStart,Flux.spread,Moving.phase,MWZ.sign,ite_true,pinch]
  ring

def wedge := two ⊓ 𝓟 {z : ℝ × ℝ | z.1 ≤ z.2}

def strip (ha : a < 0) (v : ℝ) (z : ℝ × ℝ) :=
  if h : z.1 < 0 ∧ z.2 < 0 then
    whole (restrictTo a z.2 ha h.2) p hi hj q b h.1 v -
      simple p (mag j) q v z.1
  else 0

theorem strip_value (eq : mag i = mag j) (ha : a < 0) (hv : v^2=p.m^2) :
    Tendsto (strip p hi hj q b ha v) wedge (𝓝 (Flux.atStart p hj q a true v)) := by
  apply ((late p hi hj q b eq ha hv).mono_left (show wedge ≤ two from inf_le_left)).congr'
  have h : ∀ᶠ z in two, z.1 < 0 ∧ z.2 < 0 :=
    (left.eventually self_mem_nhdsWithin).and (right.eventually self_mem_nhdsWithin)
  filter_upwards [h.filter_mono (show wedge ≤ two from inf_le_left),
    (show {z : ℝ × ℝ | z.1 ≤ z.2} ∈ wedge from mem_inf_of_right (mem_principal_self _))]
    with z hz zz
  have t : z.1 ≤ (restrictTo a z.2 ha hz.2).b := zz
  rw [strip,dite_eq_left hz,separate _ p hi hj q b eq t hv,add_sub_cancel_left]
  rfl
  
theorem iterated (eq : mag i = mag j) (hl : 0 < p.l) (hv : v^2=p.m^2) :
    (∀ a : ℝ, ∀ ha : a < 0,
      Tendsto (strip p hi hj q b ha v) wedge (𝓝 (Flux.atStart p hj q a true v))) ∧
    Tendsto (fun a => Flux.atStart p hj q a true v) atBot
      (𝓝 (Flux.residue p (mag j) q true v)) :=
  ⟨fun _ ha => strip_value p hi hj q b eq ha hv, Flux.past p hj q true hl v⟩

include hj in
theorem survives (hl : 0 < p.l) (ha : p.α ≠ 0) (hz : p.c ≠ 0) (hc : p.c ≠ 1) (hv : v^2=p.m^2) :
    Flux.residue p (mag j) q true v ≠ 0 := Flux.nonzero p q true hj hl ha hz hc hv
end MWZ.Trace
