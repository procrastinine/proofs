module

public import Squeezing.QuarticThermalPauli
public import Squeezing.QuarticThermalSpectatorMatch

@[expose] public section

/-!
# Pauli degree of the two comparison Hamiltonians

The spectator Casimir has degree two. A fixed power of this operator
therefore gives a fixed interaction order, independently of the number
of sites. Only the quadratic charge term is multiplied by that power.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench Axial

variable {N : ℕ}

theorem profile_product (N : ℕ) (F G : ℝ → ℝ) :
    profile N (fun x => F x * G x) = profile N F * profile N G := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [mul_apply_eq_comp,profile_apply,profile_apply,profile_apply,Complex.ofReal_mul,mul_assoc]

theorem potential_operator (N : ℕ) (b : ℝ) :
    profile N (potential N b) =
      ((b/N:ℝ):ℂ) • (jz N)^2 + (profile N (fun m => (1/(N:ℝ)^3)*m^2)) * (jz N)^2 := by
  have he : potential N b =
      (fun m => b/N*m^2 + ((1/(N:ℝ)^3)*m^2)*(1*m^2)) := by
    funext m
    unfold potential
    ring
  rw [he,profile_add,profile_quadratic N (b/N),profile_product N
    (fun m => 1/(N:ℝ)^3*m^2) (fun m => 1*m^2),profile_quadratic _ 1,
    Complex.ofReal_one,one_smul ℂ ((jz N)^2)]

theorem reduction_operator (N : ℕ) :
    profile N (potential N 1) - profile N (potential N 0) = ((1/N:ℝ):ℂ) • (jz N)^2 := by
  rw [potential_operator,potential_operator,zero_div,Complex.ofReal_zero,zero_smul ℂ ((jz N)^2),
    zero_add,add_sub_cancel_right]

namespace Order

variable {Edge : Type*} [Fintype Edge]

theorem potential_order (N : ℕ) (b : ℝ) : Order 4 (profile N (potential N b)) := by
  rw [potential_operator,profile_quadratic]
  have hq : Order 2 ((jz N)^2) := (charge N).pow 2
  exact ((hq.scalar _).mono (by omega)).add ((hq.scalar _).mul hq)

theorem reference_order (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) :
    Order 4 (magnet l r J b) :=
  ((base_order l r J).mono (by norm_num)).add (potential_order N b)

theorem adjusted_order {d : ℕ} {K U : Op N} (hk : Order 2 K) (hu : Order d U)
    (hd : 2 ≤ d) : Order (d+2) (adjusted K U) := by
  rw [adjusted,curved,reduction_operator]
  have hq : Order 2 ((jz N)^2) := (charge N).pow 2
  have ht : Order (2+d) (((1/N:ℝ):ℂ) • (jz N)^2 * (1-U)) :=
    (hq.scalar _).mul ((one N d).sub hu)
  exact (((hk.mono (by omega)).add ((potential_order N 0).mono (by omega))).add
    (ht.mono (by omega))).add ((hu.scalar _).mono (by omega))

theorem signal_order (a m k : ℕ) : Order (2*k) (Spectator.signal a m k) :=
  ((block _).scalar _).pow _

end Order

namespace Spectator.Cell

theorem interaction_order (n k : ℕ) :
    Order (4*k+6) (Hamiltonian n (power k)) ∧ Order 4 (reference n) := by
  refine ⟨?_,Order.reference_order _ _ _ _⟩
  have hs := Order.signal_order (255*n) n (power k)
  exact (Order.adjusted_order (Order.base_order _ _ _) hs (by unfold power; omega)).mono
    (by unfold power; omega)

end Spectator.Cell
end Squeezing.QuarticThermal
