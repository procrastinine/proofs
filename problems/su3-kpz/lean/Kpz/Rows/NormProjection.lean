import Kpz.Setting.Support

/-! Orthogonal projection onto the observables supported on a set of sites is contractive. -/

open Kpz.Setting

namespace Kpz.Rows

variable {d : ℕ} [NeZero d]

lemma norm_EL_le (Λ : Set ℤ) (v : Hs d) : ‖EL Λ v‖ ≤ ‖v‖ := by
  have h := norm_sq_EL Λ v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖v - EL Λ v‖])

end Kpz.Rows
