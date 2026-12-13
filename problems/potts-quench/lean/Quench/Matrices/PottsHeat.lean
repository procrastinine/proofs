module

public import Quench.Matrices.HeatEigen

/-!
# The biased and unbiased Potts heat kernels

A scalar energy shift removes the growth of the mesh row. Taking the
ground-state energy for this shift gives a Euclidean contraction and
preserves the ground state exactly.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix NormedSpace
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem scalar_exp (t : ℝ) :
    exp (t • (1 : Matrix I I ℝ)) = Real.exp t • (1 : Matrix I I ℝ) := by
  apply Matrix.mulVec_injective
  funext x
  rw [smul_mulVec, one_mulVec]
  have he : (1 : Matrix I I ℝ) *ᵥ x = (1 : ℝ) • x := by simp
  simpa only [mul_one] using exp_eigen he t

theorem add_identity (t : ℝ) (M : Matrix I I ℝ) :
    exp (t • (1 : Matrix I I ℝ) + M) = Real.exp t • exp M := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left t),
    scalar_exp, smul_mul_assoc, one_mul]

end Quench.Heat

namespace Quench.Potts

open Matrix NormedSpace Filter Topology

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- Evolution through imaginary time t with the energy origin at E. -/
def heat (s : Equiv.Perm J) (E t : ℝ) : Matrix (J → C) (J → C) ℝ :=
  exp (t • (E • (1 : Matrix (J → C) (J → C) ℝ) - H s))

theorem heat_unshifted (s : Equiv.Perm J) (t : ℝ) :
    heat (C := C) s 0 t = exp ((-t) • H s) := by simp [heat]

theorem heat_add (s : Equiv.Perm J) (E t u : ℝ) :
    heat (C := C) s E (t+u) = heat s E t * heat s E u := by
  unfold heat
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_right u).smul_left t)]

theorem heat_zero (s : Equiv.Perm J) (E : ℝ) : heat (C := C) s E 0 = 1 := by
  rw [heat, zero_smul, NormedSpace.exp_zero]

variable [Nonempty C]

theorem heat_eq (s : Equiv.Perm J) (E t : ℝ) :
    heat (C := C) s E t =
      Real.exp (t * (E - 2 * Fintype.card J)) • rawHeat s t := by
  have he : t • (E • (1 : Matrix (J → C) (J → C) ℝ) - H s) =
      (t * (E - 2 * Fintype.card J)) • (1 : Matrix (J → C) (J → C) ℝ) + t • G s := by
    rw [G, ← smul_smul, ← smul_add, sub_smul, sub_add_sub_cancel]
  rw [heat, he, Heat.add_identity, rawHeat]

theorem heat_symm (s : Equiv.Perm J) (E t : ℝ) :
    (heat (C := C) s E t)ᵀ = heat s E t := by
  rw [heat_eq, transpose_smul, rawHeat_symm]

theorem heat_nonneg (s : Equiv.Perm J) (E : ℝ) {t : ℝ} (ht : 0 ≤ t) (a b : J → C) :
    0 ≤ heat s E t a b := by
  rw [heat_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (rawHeat_nonneg s ht a b)

theorem heat_trace_pos (s : Equiv.Perm J) (E t : ℝ) :
    0 < trace (heat (C := C) s E t) := by
  obtain ⟨Ω⟩ := vacuum_exists (C := C) s
  rw [heat_eq, Matrix.trace_smul, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (Ω.trace_positive t)

theorem heat_limit (s : Equiv.Perm J) (E t : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (t * (E - 2 * Fintype.card J)) •
      (rectangle s (t/n) ^ n)) atTop (𝓝 (heat (C := C) s E t)) := by
  rw [heat_eq]
  exact tendsto_const_nhds.smul (rectangle_limit s t)

namespace Vacuum

variable {s : Equiv.Perm J} (Ω : Vacuum s C)

theorem heat_stationary (t : ℝ) : heat s Ω.energy t *ᵥ Ω.x = Ω.x := by
  rw [heat_eq, smul_mulVec, Ω.heat_eigen, smul_smul, ← Real.exp_add, ← mul_add,
    energy, sub_right_comm, sub_self, zero_sub, neg_add_cancel, mul_zero, Real.exp_zero, one_smul]

theorem heat_contraction {t : ℝ} (ht : 0 ≤ t) (y : (J → C) → ℝ) :
    (heat s Ω.energy t *ᵥ y) ⬝ᵥ (heat s Ω.energy t *ᵥ y) ≤ y ⬝ᵥ y := by
  have he : heat s Ω.energy t *ᵥ Ω.x = (1 : ℝ) • Ω.x := by rw [Ω.heat_stationary, one_smul]
  have hel : (heat s Ω.energy t)ᵀ *ᵥ Ω.x = (1 : ℝ) • Ω.x := by rw [heat_symm, he]
  simpa only [one_pow, one_mul] using
    Perron.contraction (heat_nonneg s _ ht) Ω.pos he hel y

end Vacuum

end Quench.Potts
