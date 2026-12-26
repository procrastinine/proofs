import Kpz.ThermalCorrected.MarkedResponse

/-!
# Sum of the marked responses

The marked responses are added over all marked groups of cells. Only the
groups without a connected edge contribute to leading order. Groups with
one or two connected edges are estimated by the expansion in the rapidity,
and longer groups by the smallness of their edges.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

open Kpz.ThermalState.Block Kpz.Experiment Kpz.Yangian.Corrected
open scoped MatrixOrder ComplexOrder
variable {q : One d} {S : Cartesian (One d)}

namespace Renewal.Margin

open Kpz.ThermalTransport.FiniteRow.SpinMoment Cartesian Kpz.ThermalCurrent
open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded

variable {m w p s L : ℕ} {Law₀ : Law} {τ u K b a : ℝ}
    {ι : ℕ → Type} {A : ∀ n, Finset (ι n)} {F : ∀ n, Family (ι n) (Obs d (n+1))}

section Moments
variable (R : Cluster.Rates Law₀ m)

/-- Moments of the envelope over the marked groups. -/
def bound (j : ℕ) := ∑' x : Margin m, mass Law₀ x * envelope R x * (size x:ℝ)^j

lemma bound_nonneg (j : ℕ) : 0 ≤ bound R j := tsum_nonneg fun x =>
  mul_nonneg (mul_nonneg (positive Law₀ x) (envelope_pos R x).le) (by positivity)

/-- A family controlled by the envelope has finite moments. -/
theorem controlled {X : Margin m → ℂ} {C : ℝ} (h : ∀ x, ‖X x‖ ≤ envelope R x * C) (j : ℕ) :
    Summable (fun x => mass Law₀ x * ‖X x‖ * (size x:ℝ)^j) ∧
      (∑' x, mass Law₀ x * ‖X x‖ * (size x:ℝ)^j) ≤ bound R j * C := by
  have he := (moments R j).hasSum.mul_right C
  have ht (x : Margin m) : mass Law₀ x * ‖X x‖ * (size x:ℝ)^j ≤
      mass Law₀ x * envelope R x * (size x:ℝ)^j * C :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x) (positive Law₀ x))
      (by positivity)).trans_eq (by ring)
  have hs' := he.summable.of_nonneg_of_le
    (fun x => mul_nonneg (mul_nonneg (positive Law₀ x) (norm_nonneg _)) (by positivity)) ht
  exact ⟨hs',(hs'.tsum_le_tsum ht he.summable).trans_eq he.tsum_eq⟩

end Moments

/-- The marked response in a chain of the length of the group. -/
def markAt (η : Bond d) (β : ℝ) (M : Obs d 2) (U : ∀ n, (F n).Intervals (A n) L K p s)
    (hu : |u| ≤ 1/2) (w : ℕ) (x : Margin m) := mark η β M (U (size x - 1)) hu w x

/-- The leading part of a marked response in a chain of the same length. -/
def leadingAt (η : Bond d) (β : ℝ) (M : Obs d 2) (F : ∀ n, Family (ι n) (Obs d (n+1)))
    (A : ∀ n, Finset (ι n)) (s : ℕ) (u : ℝ) (x : Margin m) :=
  leading η β M (F (size x - 1)) (A (size x - 1)) x s u

/-- A group of four cells as a marked group. -/
def alone (k : Core m) : Margin m := (k,[],[])

/-- The leading parts are added over the four cells around the mark. -/
lemma leading_sum (M : Obs d 2) {Λ : ℂ}
    (h₁ : HasSum (fun k : Core m => (Core.mass Law₀ k:ℂ) *
      spinTerm η β M (F (size (alone k)-1)) (alone k)) 0)
    (h₂ : HasSum (fun k : Core m => (Core.mass Law₀ k:ℂ) *
      chargeTerm η β M (F (size (alone k)-1)) (A (size (alone k)-1)) (alone k)) Λ) :
    HasSum (fun x : Margin m => (mass Law₀ x:ℂ) * leadingAt η β M F A s u x)
      ((u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*Λ) := by
  have hi : Function.Injective (alone (m:=m)) := fun x y h => congrArg Prod.fst h
  refine (hi.hasSum_iff fun x hx => ?_).mp ?_
  · have hl : links x ≠ 0 := fun hl => hx ⟨x.1,by
      obtain ⟨k,l,r⟩ := x
      have h₁ : l.length = 0 ∧ r.length = 0 := Nat.add_eq_zero_iff.mp hl
      rw [List.length_eq_zero_iff.mp h₁.1,List.length_eq_zero_iff.mp h₁.2]
      rfl⟩
    rw [leadingAt,leading,ite_eq_right hl,mul_zero]
  · have h := (h₁.mul_left (prefactor s u)).add
      (h₂.mul_left ((u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)))
    rw [mul_zero,zero_add] at h
    refine h.congr_fun fun k => ?_
    have hm : mass Law₀ (alone k) = Core.mass Law₀ k := by
      rw [mass_eq]
      simp [alone,weight]
    change (mass Law₀ (alone k):ℂ) * leadingAt η β M F A s u (alone k) = _
    rw [hm,leadingAt,leading,ite_eq_left (by rfl : links (alone k) = 0)]
    ring

/-- Constant for groups with few connected edges. -/
def fewCost (L : ℕ) (K a q M : ℝ) :=
  (2/q)^2*(M*(2*(52480*Family.fieldCost L K ^ 2)/a^4))

/-- Constant for groups with many connected edges. -/
def manyCost (B q M : ℝ) := (B/q)^3*M

variable [∀ n, DecidableEq (ι n)]
variable (h : Isotropic η S) (hx : ∀ n, RealSpins S (F n) (A n))
    (ht : ∀ n, (F n).Tested (A n) r) (hc : ∀ n, (F n).Windows (A n) L K)
    (U : ∀ n, (F n).Intervals (A n) L K p s) (hu : |u| ≤ 1/2)
    (hR : Ready L K τ p s) (hs : 4 ≤ s) (hp : 2 ≤ p) (hw₀ : 0 < w)
    (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L) (hτ : |u| ≤ τ/2) (hw : w ≤ m+1)
    (hb : Disc (budget L K) b) (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a)
    (R : Cluster.Rates Law₀ m) (he : 16 * growthRate (budget L K) * a ≤ R.c/2)
    (hj : 2*Family.joinCost L p w K / R.q ≤ s) (M : Obs d 2)
include h hx ht hc hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua he hj

theorem mark_close (x : Margin m) :
    ‖markAt η β M U hu w x - leadingAt η β M F A s u x‖ ≤ envelope R x *
      (fewCost L K a R.q ‖M‖*u^4/s + manyCost (2*Family.joinCost L p w K) R.q ‖M‖/s^2) := by
  have hn : size x = size x-1+1 :=
    (Nat.sub_add_cancel ((Nat.le_add_left 1 m).trans (lower x))).symm
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hq := R.pos
  have hB : 0 ≤ 2*Family.joinCost L p w K :=
    mul_nonneg (by norm_num) (Family.joinCost_nonneg ..)
  have hd := Cluster.dominated R.half (shape x) (B:=2*Family.joinCost L p w K) (s:=(s:ℝ))
    (z:=markAt η β M U hu w x - leadingAt η β M F A s u x) (D:=‖M‖*s)
    (C:=‖M‖*(2*(52480*Family.fieldCost L K ^ 2)/a^4)*u^4/s) (by positivity) (by positivity)
    hB hs₀ hj (fun _ => ?_) (fun hl => ?_)
  · refine hd.trans_eq (congrArg (envelope R x * ·) ?_)
    change (2/R.q)^2*_ + (_/R.q)^3/(s:ℝ)^3*_ = _
    unfold fewCost manyCost
    field_simp
  · have hh := mark_error (β:=β) M (U (size x-1)) hu h (hx _) hn (ht _) (hc _) (by omega) hp
      (by nlinarith : r ≤ w) (by omega) hw hb ha hab hz hua
    refine hh.trans ?_
    rw [shape_links,shape_size]
    have hx₀ : (0:ℝ) ≤ size x := Nat.cast_nonneg _
    have hg : Real.exp (16*growthRate (budget L K)*a*size x) ≤ Real.exp (R.c/2*size x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hx₀)
    calc
      _ = 2^links x*((Real.exp (16*growthRate (budget L K)*a*size x)*(size x:ℝ)^2)*
          (‖M‖*(2*(52480*Family.fieldCost L K ^ 2)/a^4)*u^4/s)) := by
        unfold traceBudget
        field_simp
      _ ≤ 2^links x*((Real.exp (R.c/2*size x)*(size x:ℝ)^2)*
          (‖M‖*(2*(52480*Family.fieldCost L K ^ 2)/a^4)*u^4/s)) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm
  · rw [shape_links] at hl ⊢
    have hz' : leadingAt η β M F A s u x = 0 := ite_eq_right (by omega)
    rw [hz',sub_zero]
    exact mark_bound η β M (U (size x-1)) hu hn (ht _) (hc _) hR hs (by omega) hw₀ hr hL hτ hw

/-- The sum of all marked responses. -/
theorem mark_total {Λ : ℂ}
    (h₁ : HasSum (fun k : Core m => (Core.mass Law₀ k:ℂ) *
      spinTerm η β M (F (size (alone k)-1)) (alone k)) 0)
    (h₂ : HasSum (fun k : Core m => (Core.mass Law₀ k:ℂ) *
      chargeTerm η β M (F (size (alone k)-1)) (A (size (alone k)-1)) (alone k)) Λ) :
    Summable (fun x : Margin m => (mass Law₀ x:ℂ) * markAt η β M U hu w x) ∧
    ‖(∑' x : Margin m, (mass Law₀ x:ℂ) * markAt η β M U hu w x) -
      (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*Λ‖ ≤ bound R 0 *
      (fewCost L K a R.q ‖M‖*u^4/s + manyCost (2*Family.joinCost L p w K) R.q ‖M‖/s^2) := by
  have hl := leading_sum (s:=s) (u:=u) M h₁ h₂
  obtain ⟨hd,hd'⟩ := controlled R (X:=fun x => markAt η β M U hu w x - leadingAt η β M F A s u x)
    (mark_close h hx ht hc U hu hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua R he hj M) 0
  have he' (x : Margin m) : mass Law₀ x *
      ‖markAt η β M U hu w x - leadingAt η β M F A s u x‖ * (size x:ℝ)^0 =
      ‖(mass Law₀ x:ℂ) * markAt η β M U hu w x - (mass Law₀ x:ℂ) * leadingAt η β M F A s u x‖ := by
    rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (positive Law₀ x),pow_zero,mul_one]
  simp_rw [he'] at hd hd'
  have hd₀ := hd.of_norm
  have hs' : Summable (fun x : Margin m => (mass Law₀ x:ℂ) * markAt η β M U hu w x) :=
    (hd₀.add hl.summable).congr fun x => sub_add_cancel _ _
  refine ⟨hs',?_⟩
  rw [← hl.tsum_eq,← hs'.tsum_sub hl.summable]
  exact (norm_tsum_le_tsum_norm hd).trans hd'

end Renewal.Margin

end Kpz.ThermalTransport.FiniteRow
