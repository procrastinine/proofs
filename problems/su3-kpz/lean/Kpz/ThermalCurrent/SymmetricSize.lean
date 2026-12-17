import Kpz.Inputs.EndSym

/-!
# The dimension loss of a symmetric register

A polynomial bound, uniform over the length of the register, keeps
the cost of taking an unnormalized trace inside a logarithmic buffer.
-/

namespace Kpz.ThermalCurrent

open Kpz.Lax

theorem sym_dim {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    Fintype.card (SymIdx d s) ≤ (s+1)^d := by
  rw [Inputs.symIdx_card hd, show s + d - 1 = s + (d-1) by omega]
  exact (Nat.choose_add_le_add_one_pow s (d-1)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

end Kpz.ThermalCurrent
