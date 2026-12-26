import Kpz.ThermalCorrected.MarkedSum

/-!
# Absolute sums of the marked responses

The marked responses are bounded uniformly in the spin of the register, up
to a factor that is summable over all marked groups.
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

lemma prefactor_norm {s : ℕ} (hs : 0 < s) {u : ℝ} (hu : |u| ≤ 1) : ‖prefactor s u‖ ≤ 1 := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : scalarFactor (cas s) (u:ℂ) = ((1+u^2*((s:ℝ)⁻¹^2*(s*(s+2)/4)) : ℝ) : ℂ) := by
    rw [scalarFactor,cas]
    push_cast
    ring
  have h₂ : (1:ℝ) ≤ 1+u^2*((s:ℝ)⁻¹^2*(s*(s+2)/4)) := le_add_of_nonneg_right (by positivity)
  have e : spinScale s = ((4*(s*(s+2)/12)/(s:ℝ)^2 : ℝ) : ℂ) := by
    rw [spinScale]
    push_cast
    ring
  have h₃ : ‖spinScale s‖ ≤ 1 := by
    rw [e,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    nlinarith
  rw [prefactor,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,h₁,Complex.norm_real,
    Real.norm_of_nonneg (by linarith),div_le_iff₀ (by linarith)]
  have h₄ : |u|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
  calc
    _ ≤ (1:ℝ)*1 := mul_le_mul h₄ h₃ (norm_nonneg _) zero_le_one
    _ ≤ _ := by linarith

variable {m w p s L : ℕ} {Law₀ : Law} {τ u K b a B : ℝ}
    {ι : ℕ → Type} {A : ∀ n, Finset (ι n)} {F : ∀ n, Family (ι n) (Obs d (n+1))}

/-- Constant for the leading part of a marked response. -/
def leadCost (M σ B : ℝ) := M*(σ+B)

lemma leading_bound (R : Cluster.Rates Law₀ m) (hs : 4 ≤ s) (hz : 0 ≤ u) (hu : u ≤ 1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS : ∀ n, ‖Q (F n).S 0 (n+1) 2‖ ≤ ((n+1:ℕ):ℝ)*σ)
    (hB : ∀ n, ‖(F n).corrected (A n) 0 (n+1) 2‖ ≤ B*((n+1:ℕ):ℝ)^2)
    (M : Obs d 2) (x : Margin m) :
    ‖leadingAt η β M F A s u x‖ ≤ envelope R x * leadCost ‖M‖ σ B := by
  have hs₁ : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < s := by linarith
  have hn : size x-1+1 = size x :=
    Nat.sub_add_cancel ((Nat.le_add_left 1 m).trans (lower x))
  have hl : (1:ℝ) ≤ size x := by exact_mod_cast (Nat.le_add_left 1 m).trans (lower x)
  have hB₀ : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0)
    rwa [Nat.zero_add,Nat.cast_one,one_pow,mul_one] at h
  have hC : 0 ≤ leadCost ‖M‖ σ B := by unfold leadCost; positivity
  rw [leadingAt,leading]
  split
  · next h =>
    have h₁ : ‖spinTerm η β M (F (size x-1)) x‖ ≤ ‖M‖*((size x:ℝ)^2*σ) := by
      refine (test_bound η β M hn.symm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (hS _).trans (mul_le_mul_of_nonneg_right ?_ hσ)
      rw [show ((size x-1+1:ℕ):ℝ) = size x from congrArg _ hn]
      nlinarith
    have h₂ : ‖chargeTerm η β M (F (size x-1)) (A (size x-1)) x‖ ≤ ‖M‖*(B*(size x:ℝ)^2) := by
      refine (test_bound η β M hn.symm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (hB (size x-1)).trans_eq ?_
      rw [show ((size x-1+1:ℕ):ℝ) = size x from congrArg _ hn]
    have h₃ : ‖(u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)‖ ≤ 1 := by
      have e : (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3) =
          ((u^3*(2*(s+2)/(3*(s:ℝ)^2)) : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring
      rw [e,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      have h₄ : u^3 ≤ 1 := pow_le_one₀ hz hu
      have h₅ : 2*(s+2)/(3*(s:ℝ)^2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      exact mul_le_one₀ h₄ (by positivity) h₅
    have he : (size x:ℝ)^2 ≤ envelope R x := by
      rw [envelope_eq,h,pow_zero,one_mul]
      exact le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp (by have := R.tilt; positivity))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (prefactor_norm (by omega) (by rwa [abs_of_nonneg hz])) h₁
      (norm_nonneg _) zero_le_one) (mul_le_mul h₃ h₂ (norm_nonneg _) zero_le_one)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he hC)
    unfold leadCost
    ring
  · rw [norm_zero]
    exact mul_nonneg (envelope_pos R x).le hC

variable [∀ n, DecidableEq (ι n)]
variable (h : Isotropic η S) (hx : ∀ n, RealSpins S (F n) (A n))
    (ht : ∀ n, (F n).Tested (A n) r) (hc : ∀ n, (F n).Windows (A n) L K)
    (U : ∀ n, (F n).Intervals (A n) L K p s) (hu : |u| ≤ 1/2)
    (hR : Ready L K τ p s) (hs : 4 ≤ s) (hp : 2 ≤ p) (hw₀ : 0 < w)
    (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L) (hτ : |u| ≤ τ/2) (hw : w ≤ m+1)
    (hb : Disc (budget L K) b) (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a)
    (R : Cluster.Rates Law₀ m) (he : 16 * growthRate (budget L K) * a ≤ R.c/2)
    (hj : 2*Family.joinCost L p w K / R.q ≤ s) (M : Obs d 2)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS : ∀ n, ‖Q (F n).S 0 (n+1) 2‖ ≤ ((n+1:ℕ):ℝ)*σ)
    (hB : ∀ n, ‖(F n).corrected (A n) 0 (n+1) 2‖ ≤ B*((n+1:ℕ):ℝ)^2)

/-- Constant for all marked responses. -/
def markCost (L p w : ℕ) (K a q M σ B : ℝ) :=
  leadCost M σ B + (fewCost L K a q M + manyCost (2*Family.joinCost L p w K) q M)

include h hx ht hc hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua he hj hσ hS hB

/-- The marked responses are bounded uniformly in the spin of the register. -/
theorem marked_bound (x : Margin m) :
    ‖markAt η β M U hu w x‖ ≤ envelope R x * markCost L p w K a R.q ‖M‖ σ B := by
  have hs₁ : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < s := by linarith
  have hu₁ : u ≤ 1 := by rw [abs_of_nonneg hz] at hu; linarith
  have hq := R.pos
  have h₁ := mark_close (β:=β) h hx ht hc U hu hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua R he hj M x
  have h₂ := leading_bound (η:=η) (β:=β) (F:=F) (A:=A) R hs hz hu₁ hσ hS hB M x
  have hF : 0 ≤ fewCost L K a R.q ‖M‖ := by unfold fewCost; positivity
  have hG : 0 ≤ manyCost (2*Family.joinCost L p w K) R.q ‖M‖ := by
    have := Family.joinCost_nonneg L p w K
    unfold manyCost
    positivity
  have h₃ : fewCost L K a R.q ‖M‖*u^4/s ≤ fewCost L K a R.q ‖M‖ := by
    rw [div_le_iff₀ hs₀]
    refine mul_le_mul_of_nonneg_left ?_ hF
    exact (pow_le_one₀ hz hu₁).trans (by linarith)
  have h₄ : manyCost (2*Family.joinCost L p w K) R.q ‖M‖/s^2 ≤
      manyCost (2*Family.joinCost L p w K) R.q ‖M‖ :=
    div_le_self hG (one_le_pow₀ (by linarith))
  have h₅ := norm_le_norm_sub_add (markAt η β M U hu w x) (leadingAt η β M F A s u x)
  have h₆ := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (envelope_pos R x).le
  rw [markCost,mul_add]
  linarith

end Renewal.Margin

end Kpz.ThermalTransport.FiniteRow
