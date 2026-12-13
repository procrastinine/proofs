module

public import Quench.Potts.Pressure.PressureSlope
public import Quench.Potts.Pressure.SineField
public import Quench.Potts.RowMomentum
public import Quench.Potts.RowBasis

/-!
# Finite-ring speed and energy bounds for the critical Potts family
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {n : ℕ}
  (P : Bulk l)

theorem velocity_pos (hl : 0 ≤ l) (hl' : l < π/2) : 0 < velocity l :=
  div_pos pi_pos (mul_pos (by norm_num) (clock_pos hl hl'))

namespace RowLine

variable (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

theorem deficit_eq :
    L.deficit P = clock l * (L.energy - Ω.energy) + Ω.line.deficit P := by
  simp only [deficit,initial,Ω.line_energy]
  ring

theorem deficit_upper (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.deficit P ≤ clock l * (L.energy - Ω.energy) + (q C-1)/4*π/n := by
  rw [L.deficit_eq P Ω]
  exact add_le_add le_rfl (Ω.deficit_le P hn hq hl hl')

/-- The Hamiltonian and the physical shift on each eigenline of the
commuting rows. The error has a size-independent explicit coefficient. -/
theorem speed (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    velocity l * (‖1 - L.value ((shift (finRotate n).symm).map Complex.ofReal)‖ -
      (q C - 1) / 2 / n) ≤ L.energy - Ω.energy := by
  let P := Factor.normalization hl hl'
  have ha := L.endpoint_distance P hn hq hl hl'
  have hb := L.deficit_upper P Ω hn hq hl hl'
  rw [velocity,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num) (clock_pos hl hl'))]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith

theorem speed_momentum (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    velocity l * (‖1 - Complex.exp (L.momentum * Complex.I)‖ - (q C - 1) / 2 / n) ≤
      L.energy - Ω.energy := by
  rw [← L.physical_shift_exp]
  exact L.speed Ω hn hq hl hl'

end RowLine

theorem speed_basis (e : Equiv.Perm C) (Ω : Vacuum (finRotate n) C)
    (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    ∃ b : OrthonormalBasis (Fin n → C) ℂ (EuclideanSpace ℂ (Fin n → C)), ∀ k,
      ∃ E : ℝ, ∃ u : ℂ,
        (H (finRotate n)).map Complex.ofReal *ᵥ (b k).ofLp = (E:ℂ) • (b k).ofLp ∧
        (shift (finRotate n).symm).map Complex.ofReal *ᵥ (b k).ofLp = u • (b k).ofLp ∧
        (∃ w : ℂ, (relabel (Fin n) e).map Complex.ofReal *ᵥ (b k).ofLp = w • (b k).ofLp) ∧
        velocity l * (‖1 - u‖ - (q C - 1) / 2 / n) ≤ E - Ω.energy := by
  obtain ⟨b,hb⟩ := row_basis (finRotate n) e
  refine ⟨b,fun k => ?_⟩
  obtain ⟨L,hL,hc⟩ := hb k
  rw [← hL]
  exact ⟨_,_,L.H_action,L.physical_shift_eigen,⟨_,hc⟩,L.speed Ω hn hq hl hl'⟩

end Quench.Potts
end
