module

public import Squeezing.OAT
public import Squeezing.Exchange

@[expose] public section


/-! # The OAT bath as a sum over the actual qubit basis -/

noncomputable section
namespace Squeezing.SpinBath

open Squeezing.Exchange

/-- Twice the eigenvalue of the collective J_z. -/
def bathCharge {n : ℕ} (x : Config n) : ℝ := ∑ i, if x i then (1:ℝ) else -1

theorem charge_insert {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Config n) :
    bathCharge (i.insertNth (α := fun _ => Bool) b x) =
      (if b then (1:ℝ) else -1) + bathCharge x := by
  dsimp only [bathCharge]
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- Split the computational-basis sum at an arbitrary site i. -/
theorem sum_insert {n : ℕ} (i : Fin (n+1)) (F : Config (n+1) → ℂ) :
    (∑ x, F x) = ∑ b : Bool, ∑ x : Config n, F (i.insertNth (α := fun _ => Bool) b x) := by
  have h := (Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i).sum_comp F
  rw [← h, Fintype.sum_prod_type]
  rfl

theorem bath_sum (n : ℕ) (F : ℂ → ℂ) (u : ℂ) :
    (∑ x : Config n, F (u + (bathCharge x:ℂ))) = 2^n * OAT.bathAverage n F u := by
  induction n generalizing u with
  | zero => simp [bathCharge, OAT.bathAverage]
  | succ n ih =>
    rw [sum_insert (0 : Fin (n+1)), Fintype.sum_bool]
    simp only [charge_insert, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_one, ← add_assoc]
    rw [ih, ih, OAT.bathAverage, pow_succ, sub_eq_add_neg]
    ring

/-- The unnormalized reduced-density bath factor is the sum of genuine
    computational-basis bra/ket OAT phases for all 2^n bath configurations. -/
theorem bath_weight (μ a b : ℝ) (n : ℕ) :
    (∑ x : Config n, star (OAT.ketPhase μ (a+bathCharge x)) *
      OAT.ketPhase μ (b+bathCharge x)) = (2:ℂ)^n * OAT.entry n μ a b := by
  change (∑ x : Config n, (starRingEnd ℂ) (OAT.ketPhase μ (a+bathCharge x)) *
    OAT.ketPhase μ (b+bathCharge x)) = _
  simp_rw [OAT.phase_from_ket]
  simpa only [zero_add, OAT.entry] using! bath_sum n (OAT.phase μ a b) 0

end Squeezing.SpinBath
