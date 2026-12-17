import Kpz.ThermalCurrent.VertexRayReflection

/-!
# Ordering the physical weights

Every real functional nonnegative on the positive roots is maximized
at a highest column. Conversely, a weight killed by a raising operator
has nonnegative pairing with the corresponding root. At zero pairing
its lowering operator vanishes as well.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace StringWeight

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ}


private lemma orthogonal (hx : U.HighestColumn μ x) (P : (L → ℝ) → Prop) (hp : P μ)
    (hu : ∀ η j, P η → P (η - U.rootWeight j)) (hy : U.Lowered x Y) :
    ∀ ⦃η X⦄, U.HasWeight X η → ¬ P η → Xᴴ * Y = 0 := by
  induction hy with
  | start c =>
    intro η X hw ht
    have he : U.HasWeight (x*c) μ := fun a => by
      rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]
    exact hw.orthogonal he (fun e => ht (e.symm ▸ hp))
  | zero => exact fun _ _ _ _ => Matrix.mul_zero _
  | add _ _ ih ik =>
    intro η X hw ht
    rw [mul_add,ih hw ht,ik hw ht,zero_add]
  | smul z _ ih =>
    intro η X hw ht
    rw [mul_smul_comm,ih hw ht,smul_zero]
  | lower j _ ih =>
    intro η X hw ht
    rw [RootBrackets.F,← mul_assoc,← Matrix.conjTranspose_mul]
    exact ih (step (U.adjoint_raise j) hw)
      (fun h => ht (by simpa only [add_sub_cancel_right] using hu _ j h))

/-- A property of weights propagates from the highest weight if it is
stable under subtraction of every positive root. -/
theorem stable (hV : V.cT ≠ 0) (hx : U.HighestColumn μ x)
    (P : (L → ℝ) → Prop) (hp : P μ) (hu : ∀ η j, P η → P (η - U.rootWeight j))
    (hw : U.HasWeight X η) (hn : X ≠ 0) : P η := by
  by_contra h
  exact hn (Matrix.conjTranspose_mul_self_eq_zero.mp
    (orthogonal hx P hp hu (RootBasis.Lowered.all hx hV X) hw h))

theorem below (hV : V.cT ≠ 0) (hx : U.HighestColumn μ x)
    (hu : ∀ j, 0 ≤ u ⬝ᵥ U.rootWeight j) (hw : U.HasWeight X η) (hn : X ≠ 0) :
    u ⬝ᵥ η ≤ u ⬝ᵥ μ := by
  exact stable hV hx (fun ξ => u ⬝ᵥ ξ ≤ u ⬝ᵥ μ) le_rfl
    (fun ξ j h => by rw [dotProduct_sub]; exact (sub_le_self _ (hu j)).trans h) hw hn

theorem dominant [Nonempty J] (h : RootFrame U ρ)
    (hw : U.HasWeight X η) (hn : X ≠ 0) {i : J} (he : U.E i * X = 0) :
    0 ≤ U.rootWeight i ⬝ᵥ η ∧ (U.rootWeight i ⬝ᵥ η = 0 → U.F i * X = 0) := by
  have hp := square_positive U i
  obtain ⟨k,hk,ht⟩ := last (U.adjoint_lower i) hw hn (by
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact hp)
  have hh := length (U.adjoint_lower i) hw (h.coroot i) he hk ht
  constructor
  · exact nonneg_of_mul_nonneg_right (hh.symm ▸ mul_nonneg (Nat.cast_nonneg _) hp.le)
      (by norm_num : (0:ℝ) < 2)
  intro hz
  rw [hz,mul_zero] at hh
  have h₀ : (k:ℝ) = 0 := (mul_eq_zero.mp hh.symm).resolve_right hp.ne'
  rw [show k = 0 by exact_mod_cast h₀,pow_one] at ht
  exact ht

end StringWeight
end Kpz.ThermalCurrent
