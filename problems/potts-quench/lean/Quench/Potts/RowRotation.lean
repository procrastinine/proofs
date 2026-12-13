module

public import Quench.Potts.Twist.Exchange
public import Quench.Potts.RowEvolution

/-!
# Unnormalised and vacuum-normalised oblique torus traces

The rotation identity uses the same complex spectral parameter on both
sides. Before vacuum normalization the overall scalar is identical on
the two arrays. Dividing by the respective Perron-line values contributes
an explicit factor depending on each circumference.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n m : ℕ}

def barePair (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (l : ℝ) (z : ℂ) :=
  (shift (finRotate n) (C := C)).map Complex.ofReal * (entireRow C (finRotate n) l z)^2

theorem barePair_eq (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (l : ℝ) (z : ℂ) :
    barePair C n l z = (Twist.plain C (finRotate n)).square
      (amplitude l (1-z)) (amplitude l z / (2 * (Real.cos l : ℂ))) := by
  rw [Twist.square, Twist.shiftK_ofReal, ← Matrix.transpose_map,
    Twist.plain_physical_transpose, Twist.plain_homogeneous]
  rfl

theorem barePair_rotate (C : Type*) [Fintype C] [DecidableEq C]
    (hn : 0 < n) (hm : 0 < m) (l : ℝ) (z : ℂ) :
    trace (barePair C n l z ^ m) = trace (barePair C m l z ^ n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  have he := Twist.exchange_periods n m (Commute.refl (1 : Equiv.Perm C))
    (amplitude l (1-z)) (amplitude l z / (2 * (Real.cos l : ℂ))) (fun _ => 1)
  have hz (k : ℕ) : Twist.closure (Twist.global (Fin k) (1 : Equiv.Perm C))
      (fun _ => (1 : ℂ)) = 1 := by
    ext b a
    change (if a = b then 1 else 0) = (1 : Matrix _ _ ℂ) b a
    simp [Matrix.one_apply, eq_comm]
  rw [barePair_eq, barePair_eq]
  simpa only [hz, one_mul, Twist.ring_one] using he

variable [Nonempty C] (Ω : Vacuum (finRotate n) C) (Ψ : Vacuum (finRotate m) C)

theorem pairMatrix_eq (l : ℝ) (z : ℂ) :
    pairMatrix Ω l z = ((Ω.line.entireValue l z)⁻¹ ^ 2) • barePair C n l z := by
  rw [pairMatrix, Matrix.mul_smul]
  rfl

theorem pairMatrix_power_trace (l : ℝ) (z : ℂ) (k : ℕ) :
    trace (pairMatrix Ω l z ^ k) =
      (Ω.line.entireValue l z)⁻¹ ^ (2*k) * trace (barePair C n l z ^ k) := by
  rw [pairMatrix_eq, smul_pow, trace_smul, smul_eq_mul, pow_mul]

theorem pairMatrix_rotate (hn : 0 < n) (hm : 0 < m) (l : ℝ) (z : ℂ)
    (hΨ : Ψ.line.entireValue l z ≠ 0) :
    trace (pairMatrix Ω l z ^ m) =
      (Ψ.line.entireValue l z) ^ (2*n) / (Ω.line.entireValue l z) ^ (2*m) *
        trace (pairMatrix Ψ l z ^ n) := by
  rw [pairMatrix_power_trace, pairMatrix_power_trace, barePair_rotate C hn hm,
    div_eq_inv_mul, ← inv_pow, mul_assoc _ (Ψ.line.entireValue l z ^ (2*n)),
    ← mul_assoc (Ψ.line.entireValue l z ^ (2*n)), inv_pow (Ψ.line.entireValue l z),
    mul_inv_cancel₀ (pow_ne_zero _ hΨ), one_mul]

end Quench.Potts
