module

public import Quench.Protocol.Columns

/-!
# A real pulse on a purified state

The free part of each generator is the negative logarithm of the
reference state. Two real pulses therefore have a mixed derivative
involving only the difference of their fields. Conservation at
every time controls the state on either side.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T S : H →ₗ[ℂ] H} (ρ : Density H)
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)

abbrev leftState (v : Columns J H) := (columnReduction J ρ).state v

def BoundedState (D : ℝ) (v : Columns J H) :=
  ‖v‖ = 1 ∧ (leftState ρ v).relative ρ ≤ D

def pulse (t : ℝ) : Columns J H ≃ₗᵢ[ℂ] Columns J H :=
  move J (evolve (ρ.generator_symmetric T hT) t)

theorem pulse_zero (v : Columns J H) : pulse ρ hT 0 v = v := by
  ext
  rw [pulse,move_apply,evolve_zero]

theorem pulse_add (s t : ℝ) (v : Columns J H) :
    pulse ρ hT (s+t) v = pulse ρ hT s (pulse ρ hT t v) := by
  ext
  simp only [pulse,move_apply,evolve_add]

theorem pulse_overlap_deriv (t : ℝ) (v w : Columns J H) :
    HasDerivAt (fun s => ⟪pulse ρ hT s v,pulse ρ hS s w⟫_ℂ)
      (-I * ⟪pulse ρ hT t v,leftAction J (S-T) (pulse ρ hS t w)⟫_ℂ) t := by
  have he : ρ.generator S - ρ.generator T = S-T := sub_sub_sub_cancel_right _ _ _
  simp only [PiLp.inner_apply,pulse,move_apply,leftAction_apply,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have hd := evolve_overlap_deriv (ρ.generator_symmetric T hT)
    (ρ.generator_symmetric S hS) t (v j) (w j)
  rwa [he] at hd

omit [Fintype J] in
theorem State.expect_eq_of_diagonal {σ τ : Density H}
    (h : ∀ x, σ.diagonal x = τ.diagonal x) (hT : T.IsSymmetric) :
    σ.expect T = τ.expect T := by
  obtain ⟨e,w,he⟩ := symmetric_form hT
  simp only [State.expect_of_form _ he,h]

theorem pulse_balance {v : Columns J H} (hv : ‖v‖ = 1) (t : ℝ) :
    (leftState ρ (pulse ρ hT t v)).relative ρ + (leftState ρ (pulse ρ hT t v)).expect T =
      (leftState ρ v).relative ρ + (leftState ρ v).expect T := by
  let U := evolve (ρ.generator_symmetric T hT) t
  have he := move_diagonal ρ U hv
  unfold leftState pulse
  rw [State.relative_eq_of_diagonal ρ he,State.expect_eq_of_diagonal he hT]
  exact ρ.conservation _ T U (evolve_commute _ _)

theorem pulse_purify (σ : Density H) (t : ℝ) :
    pulse ρ hT t σ.purify = (σ.evolve (evolve (ρ.generator_symmetric T hT) t)).purify :=
  (σ.purify_evolve _).symm

theorem pulse_purify_echo (σ : Density H) (t : ℝ) :
    ⟪σ.purify,pulse ρ hT t σ.purify⟫_ℂ = σ.echo (evolve (ρ.generator_symmetric T hT) t) :=
  σ.purify_echo _

end Quench.Protocol
end
