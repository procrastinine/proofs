import Kpz.Ballistic.Cocycle

/-!
# Two moments of a concatenated pass

The cross term involves only the conditional mean on the second
interval. This distinction is needed when the mean is bounded but
the second moment grows with the length.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite Kpz.LaxFamily
open scoped MatrixOrder ComplexOrder

variable (R : Gate α d) {P : Obs d n} {Q : Obs d m}

lemma contract_product (P : Obs d n) (Q : Obs d m) (X : Joint α d n) (Y : Joint α d m) :
    contract (tensor P Q) (pad (n+m) 0 X * extendLeft R (n+m) n Y) =
      contract P (X * registerSweep R (contract Q Y) n) := by
  rw [extendLeft_eq,← pad_prefix R (by omega : n ≤ n+m),← pad_star,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← pad_mul _ _ (by omega),contract_parts]
  simp only [registerSweep,Matrix.mul_assoc]

lemma cross (hp : 0 ≤ P) (hn : ntr P = 1) (Q : Obs d m) (X : Joint α d n) (Y : Joint α d m) :
    ‖contract (tensor P Q) ((pad (n+m) 0 X)ᴴ * extendLeft R (n+m) n Y)‖ ≤
      ‖X‖ * ‖contract Q Y‖ := by
  rw [← pad_star,contract_product]
  refine (contract_norm hp hn _).trans ((norm_mul_le ..).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_left (norm_spin _ _ _) (norm_nonneg _)

lemma sum_square (hp : 0 ≤ P) (hn : ntr P = 1) (hq : 0 ≤ Q) (hm : ntr Q = 1)
    (X : Joint α d n) (Y : Joint α d m) :
    let A := pad (n+m) 0 X + extendLeft R (n+m) n Y
    ‖contract (tensor P Q) (Aᴴ * A)‖ ≤
      ‖X‖^2 + 2*‖X‖*‖contract Q Y‖ + ‖contract Q (Yᴴ * Y)‖ := by
  let A := pad (n+m) 0 X
  let B := extendLeft R (n+m) n Y
  have he : (A+B)ᴴ * (A+B) = Aᴴ*A + (Aᴴ*B + (Aᴴ*B)ᴴ) + Bᴴ*B := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,conjTranspose_mul,
      conjTranspose_conjTranspose]
    abel
  have h₁ : ‖contract (tensor P Q) (Aᴴ * A)‖ ≤ ‖X‖^2 := by
    unfold A
    rw [← pad_star,← pad_mul _ _ (by omega),contract_front _ _ _ hm]
    refine (contract_norm hp hn _).trans ((norm_mul_le ..).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
  have h₂ : ‖contract (tensor P Q) (Aᴴ*B + (Aᴴ*B)ᴴ)‖ ≤ 2 * ‖X‖ * ‖contract Q Y‖ := by
    have hc := contract_star (tensor P Q) (Aᴴ*B)
    rw [show (tensor P Q)ᴴ = tensor P Q from IsSelfAdjoint.of_nonneg (tensor_nonnegative hp hq)] at hc
    rw [map_add,hc,mul_assoc,two_mul]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact add_le_add (cross R hp hn _ _ _) (cross R hp hn _ _ _)
  have h₃ : ‖contract (tensor P Q) (Bᴴ * B)‖ ≤ ‖contract Q (Yᴴ * Y)‖ := by
    unfold B
    rw [← extend_star,← extend_mul _ _ _ le_rfl,contract_extend]
    exact (contract_norm hp hn _).trans (norm_spin _ _ _)
  change ‖contract (tensor P Q) ((A+B)ᴴ * (A+B))‖ ≤ _
  rw [he,map_add,map_add]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)

end Kpz.Ballistic
