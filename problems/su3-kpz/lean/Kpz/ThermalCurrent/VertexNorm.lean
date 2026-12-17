import Kpz.ThermalCurrent.Contraction
import Kpz.ThermalTransport.TrainCost

/-!
# Spin transport across a finite sweep

The change in the register over an interval is at most its length
times the one-vertex commutator in operator norm. In particular the
bound has no factor from the dimension of the register.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

theorem norm_vertex (i : Fin n) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ‖thA i X‖ ≤ ‖X‖ := by
  let F : Matrix (α × Fin d) (α × Fin d) ℂ →⋆ₐ[ℂ] Joint α d n :=
    { thA i with map_star' := fun Y => thA_conjTranspose i Y }
  exact NonUnitalStarAlgHom.norm_apply_le F X

theorem norm_register {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix α α ℂ) :
    ‖auxHom α ι Q‖ ≤ ‖Q‖ := by
  let F : Matrix α α ℂ →⋆ₐ[ℂ] Matrix (α × ι) (α × ι) ℂ :=
    { auxHom α ι with map_star' := fun Y => (conjTranspose_auxHom Y).symm }
  exact NonUnitalStarAlgHom.norm_apply_le F Q

theorem register_mul (R : Gate α d) (X Y : Matrix α α ℂ) (l : ℕ) :
    registerSweep R (X*Y) l = registerSweep R X l * registerSweep R Y l := by
  simp only [registerSweep, map_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.Ug R.Ugᴴ, R.Ug_unitary.2, Matrix.one_mul]

theorem register_star (R : Gate α d) (X : Matrix α α ℂ) (l : ℕ) :
    registerSweep R Xᴴ l = (registerSweep R X l)ᴴ := by
  simp only [registerSweep, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_auxHom, Matrix.mul_assoc]

/-- The operator norm of the one-vertex change. -/
def vertexCost (R : Gate α d) (Q : Matrix α α ℂ) : ℝ :=
  ‖auxHom α (Fin d) Q * R.R - R.R * auxHom α (Fin d) Q‖

variable [Nonempty α] [NeZero d] (R : Gate α d) (Q : Matrix α α ℂ)

theorem norm_spin (l : ℕ) : ‖registerSweep R Q l‖ ≤ ‖Q‖ := by
  unfold registerSweep
  refine (norm_mul_le ..).trans ?_
  rw [norm_unitary R.Ug_unitary.1, mul_one]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, norm_unitary R.Ug_unitary.1, one_mul]
  exact norm_register _

theorem sweep_cost (l : ℕ) :
    ‖registerSweep R Q l - auxHom α (Cfg d l) Q‖ ≤ l * vertexCost R Q := by
  let X := auxHom α (Cfg d l) Q
  have hj (i : Fin l) : ‖X * R.Rg i - R.Rg i * X‖ ≤ vertexCost R Q := by
    have h := norm_vertex i (auxHom α (Fin d) Q * R.R - R.R * auxHom α (Fin d) Q)
    rw [map_sub, map_mul, map_mul, thA_aux] at h
    exact h
  have hs (k : ℕ) (hk : k ≤ l) :
      ‖X * R.Uk k - R.Uk k * X‖ ≤ k * vertexCost R Q := by
    induction k with
    | zero => simp only [Gate.Uk, Matrix.mul_one, Matrix.one_mul, sub_self,
        norm_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
      let i : Fin l := ⟨k, hk⟩
      rw [R.Uk_succ hk, show X * (R.Rg i * R.Uk k) - R.Rg i * R.Uk k * X =
        (X * R.Rg i - R.Rg i * X) * R.Uk k +
        R.Rg i * (X * R.Uk k - R.Uk k * X) by noncomm_ring]
      refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
      rw [norm_unitary (R.Uk_unitary k).1, norm_unitary (R.Rg_unitary i).1,
        one_mul, mul_one, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add (ih (by omega)) (hj i)
  have h := hs l le_rfl
  rw [R.Uk_eq_Ug] at h
  have he : registerSweep R Q l - X = R.Ugᴴ * (X * R.Ug - R.Ug * X) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.Ug_unitary.1, Matrix.one_mul]
    rfl
  rw [he]
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, norm_unitary R.Ug_unitary.1, one_mul]
  exact h

end Kpz.ThermalCurrent
