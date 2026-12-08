import Kpz.Singlet.Evolve

/-! The weak polarization step (lem:singlet-response), in finite volume.

For a product state with one-site density `1 + μ s_x X` (`s_x = 1` on the left half of the chain
and `-1` on the right half) the derivative at `μ = 0` of the mean transferred charge is
`τ((Q_L - Q_R) A)` with `A = Q_L - τ_t(Q_L)`. If the total charge `Q_L + Q_R` is conserved, this
equals the variance `τ(A* A)` of the transferred charge. The identity is proved here for
arbitrary Hermitian matrices `H`, `Q_L` and any `Q_R` such that `H` commutes with `Q_L + Q_R`;
the differentiation of the product state and the passage to the infinite chain are not
formalized. -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- lem:singlet-response: `τ((Q_L - Q_R) A) = τ(A* A)` for `A = Q_L - τ_t(Q_L)`, if
`Q_L + Q_R` is conserved. -/
theorem response_identity {H QL QR : Matrix ι ι ℂ} (hH : Hᴴ = H) (hL : QLᴴ = QL)
    (hc : Commute H (QL + QR)) (t : ℝ) :
    trace ((QL - QR) * (QL - evo H t QL)) =
      trace ((QL - evo H t QL)ᴴ * (QL - evo H t QL)) := by
  have hE : (evo H t QL)ᴴ = evo H t QL := by rw [evo_conjTranspose hH, hL]
  have hQ : evo H t (QL + QR) = QL + QR := evo_of_commute hc t
  have h1 : trace (evo H t QL * (QL + QR)) = trace (QL * (QL + QR)) := by
    calc trace (evo H t QL * (QL + QR)) = trace (evo H t QL * evo H t (QL + QR)) := by rw [hQ]
      _ = trace (QL * (QL + QR)) := by rw [← evo_mul, trace_evo]
  have h2 : trace (evo H t QL * evo H t QL) = trace (QL * QL) := by rw [← evo_mul, trace_evo]
  rw [conjTranspose_sub, hL, hE]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add] at h1 ⊢
  rw [trace_mul_comm (evo H t QL) QL, trace_mul_comm (evo H t QL) QR, trace_mul_comm QL QR] at h1
  rw [trace_mul_comm (evo H t QL) QL, h2]
  linear_combination h1

/-- lem:singlet-response with the squared Hilbert--Schmidt norm. -/
theorem re_response_identity {H QL QR : Matrix ι ι ℂ} (hH : Hᴴ = H) (hL : QLᴴ = QL)
    (hc : Commute H (QL + QR)) (t : ℝ) :
    (trace ((QL - QR) * (QL - evo H t QL))).re = hs (QL - evo H t QL) := by
  rw [response_identity hH hL hc t]
  rfl

end Kpz.Singlet
