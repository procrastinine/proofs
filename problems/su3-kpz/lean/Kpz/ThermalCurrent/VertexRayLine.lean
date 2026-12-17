import Kpz.ThermalCurrent.VertexRayShift

/-!
# Multiplicity one on the fundamental symplectic restriction

Starting with a fixed weight, try to join its two sets of zeros. A
kernel vector at this step gives a detecting row for the whole space.
If the kernel is trivial, one may pass to the weight with two fewer
zeros and pull a detecting row back along the raising operator. Thus
no character formula or exterior-algebra model is required.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

variable [NeZero n]

include D H hx

theorem line (η : Fin n → ℝ) :
    ∃ z : Matrix Unit (Fin d) ℂ, ∀ y, FixedColumn U δ r η y → z * y ≠ 0 := by
  suffices h : ∀ m : ℕ, ∀ ξ : Fin n → ℝ, (univ.filter fun t => ξ t = 0).card < m →
      ∃ z : Matrix Unit (Fin d) ℂ, ∀ y, FixedColumn U δ r ξ y → z * y ≠ 0 from
    h _ η (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro ξ h; omega
  | succ m ih =>
    intro ξ hm
    by_cases ht : ∃ y, FixedColumn U δ r ξ y ∧ AllZeros U δ ξ y
    · obtain ⟨y,hy,h₀⟩ := ht
      exact ⟨yᴴ,fun _ hz => D.detect H hx hy h₀ hz⟩
    by_cases hs : ∃ y, FixedColumn U δ r ξ y
    · obtain ⟨y,hy⟩ := hs
      obtain ⟨i,j,hij⟩ := bridge hy (fun h => ht ⟨y,hy,h⟩)
      obtain ⟨k,hk⟩ := D.differences _ _ hij.lt
      have hc := decrease hij hk D.pos
      obtain ⟨z,hz⟩ := ih (ξ + U.rootWeight k) (by omega)
      refine ⟨z * U.E k, fun w hw => ?_⟩
      rw [Matrix.mul_assoc]
      exact hz _ (D.shift hij hk hw (fun he => ht ⟨w,hw,D.joined H hw hij hk he⟩))
    exact ⟨0,fun y hy => (hs ⟨y,hy⟩).elim⟩

theorem simple (η : Fin n → ℝ) :
    Module.finrank ℂ (U.leviHighest U.H U.E (fundamental n δ r) η) ≤ 1 := by
  obtain ⟨z,hz⟩ := D.line H hx η
  refine Branching.small zᵀ fun y hy he => ?_
  by_contra h
  exact hz _ (of_row hy h) (by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
      using congrArg Matrix.transpose he)

end SymplecticFrame
end Kpz.ThermalCurrent
