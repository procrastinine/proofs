module

public import Mbl.Probability.Dual
public import Mbl.Probability.Exterior
public import Mbl.Probability.ResponseSum

/-!
# Responses of sums of distinct levels

A single determinant computes the overlap of two occupied subspaces.
One formal variable records variation of the eigenvectors and the
other records the matrix element in the resampled direction. The four
coefficients give the four kernels in a response.
-/

@[expose] public section
noncomputable section

open Finset Matrix Module TrivSqZeroExt

namespace Mbl.Probability

local notation "𝔻" => DualNumber ℝ
local notation "𝔻₂" => DualNumber (DualNumber ℝ)

namespace Overlap

variable {X I : Type*} {k : ℕ} [Fintype I]

/-- Each row of the overlap matrix depends linearly on a single
one-particle vector, including its first variation. -/
def row (u : Fin k → I → 𝔻) (j : I) : (I → 𝔻) →ₗ[ℝ] Fin k → 𝔻₂ where
  toFun z a := dual (u a ⬝ᵥ z) (u a j * z j)
  map_add' z w := by
    funext a
    apply TrivSqZeroExt.ext <;> simp [dotProduct_add, mul_add]
  map_smul' c z := by
    funext a
    have hc (x y : 𝔻) : x * c • y = c • (x * y) := by
      apply TrivSqZeroExt.ext <;>
        simp only [fst_mul, DualNumber.snd_mul, fst_smul, snd_smul, smul_eq_mul] <;> ring
    apply TrivSqZeroExt.ext
    · simp only [dual_fst, Pi.smul_apply, RingHom.id_apply, fst_smul, dotProduct,
        hc, smul_sum]
    · simp only [dual_snd, Pi.smul_apply, RingHom.id_apply, snd_smul, hc]

/-- Rows refer to the second family and columns to the first. -/
def matrix (u : X → Fin k → I → 𝔻) (j : I) (x y : X) :=
  Matrix.of fun b => row (u x) j (u y b)

lemma matrix_apply (u : X → Fin k → I → 𝔻) (j : I) (x y : X) (a b : Fin k) :
    matrix u j x y b a = dual (u x a ⬝ᵥ u y b) (u x a j * u y b j) := rfl

private def equiv : 𝔻 ≃ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.fst, x.snd)
  invFun x := dual x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank (u : X → Fin k → I → 𝔻) (j : I) (p : 𝔻₂ →ₗ[ℝ] ℝ) :
    KernelRank (fun x y => p (matrix u j x y).det) (4 ^ Fintype.card I) := by
  let : IsScalarTower ℝ 𝔻₂ 𝔻₂ := ⟨by
    intro r a b
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp only [fst_mul, DualNumber.snd_mul, fst_add, snd_add, fst_smul, snd_smul,
        smul_eq_mul] <;> ring⟩
  let : Module.Finite ℝ 𝔻 := Module.Finite.of_surjective equiv.symm.toLinearMap
    equiv.symm.surjective
  refine (KernelRank.det_of_rows (R := 𝔻₂) (E := I → 𝔻) (fun x => row (u x) j) u p).mono ?_
  refine (Nat.choose_le_two_pow _ _).trans ?_
  rw [finrank_pi_fintype, sum_const, card_univ, smul_eq_mul, equiv.finrank_eq,
    finrank_prod, finrank_self, mul_comm, pow_mul]
  exact le_rfl

private def constTerm : 𝔻₂ →ₗ[ℝ] ℝ where
  toFun z := z.fst.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def parameter : 𝔻₂ →ₗ[ℝ] ℝ where
  toFun z := z.snd.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def variation : 𝔻₂ →ₗ[ℝ] ℝ where
  toFun z := z.fst.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mixed : 𝔻₂ →ₗ[ℝ] ℝ where
  toFun z := z.snd.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bound (u : X → Fin k → I → 𝔻) (j : I)
    (hu : ∀ x a b, u x a ⬝ᵥ u x b = if a = b then 1 else 0) (x y : X) :
    ‖(matrix u j x y).det.fst.fst‖ ≤ 1 := by
  let r (x : X) (a : Fin k) (i : I) := (u x a i).fst
  have he (x y : X) (a b : Fin k) :
      (u x a ⬝ᵥ u y b).fst = r x a ⬝ᵥ r y b := by
    simp only [r, dotProduct, fst_sum, fst_mul]
  have hr (x : X) (a b : Fin k) : r x b ⬝ᵥ r x a = if a = b then 1 else 0 := by
    rw [← he, hu, apply_ite TrivSqZeroExt.fst, fst_one, fst_zero]
    by_cases h : a = b
    · subst b; rfl
    · simp [h, Ne.symm h]
  rw [dual.det_fst, dual.det_fst, Real.norm_eq_abs]
  simp only [Matrix.of_apply, matrix_apply, dual_fst, he]
  exact abs_det_dot_le _ _ (hr x) (hr y)


/-- Lift the one-particle identity to any number of occupied levels.
Labels may depend arbitrarily on the witness. -/
theorem test (s : X → ℝ) (u : X → Fin k → I → 𝔻) (e : X → Fin k → 𝔻) (j : I)
    (hu : ∀ x a b, u x a ⬝ᵥ u x b = if a = b then 1 else 0)
    (he : ∀ x y a b, dual (s x - s y) 0 * (u x a j * u y b j) =
      (e x a - e y b) * (u x a ⬝ᵥ u y b)) :
    RealTest s (fun x => ∑ a, (e x a).fst) (fun x => ∑ a, (e x a).snd)
      (fun x => ∑ a, (u x a j).fst ^ 2)
      (fun x => ∑ a, 2 * (u x a j).fst * (u x a j).snd) (4 ^ Fintype.card I) := by
  let d (x y : X) := (matrix u j x y).det
  have diag (x : X) : d x x = dual 1 (∑ a, u x a j * u x a j) := by
    apply dual.det_unit
    intro a b
    rw [matrix_apply, dual_fst, hu]
    by_cases h : a = b
    · subst b; rfl
    · simp [h, Ne.symm h]
  have h (x y : X) : dual (s x - s y) 0 * (d x y).snd =
      ((∑ a, e x a) - ∑ b, e y b) * (d x y).fst :=
    dual.det_energy (matrix u j x y) _ _ _ fun b a => he x y a b
  let P : Response ℝ s (fun x => ∑ a, (e x a).fst) (fun x => ∑ a, (e x a).snd)
      (4 ^ Fintype.card I) :=
    { R := fun x y => (d x y).fst.fst
      M := fun x y => (d x y).snd.fst
      S := fun x y => (d x y).fst.snd
      N := fun x y => (d x y).snd.snd
      unit := fun x => by rw [diag, dual_fst, fst_one]
      bound := bound u j hu
      energy := by
        intro x y
        have hh := congrArg TrivSqZeroExt.fst (h x y)
        simpa only [fst_mul, dual_fst, fst_sub, fst_sum, RCLike.ofReal_real_eq_id, id] using hh
      rate := by
        intro x y
        have hh := congrArg TrivSqZeroExt.snd (h x y)
        simp only [DualNumber.snd_mul, dual_fst, dual_snd, fst_sub, snd_sub, fst_sum, snd_sum,
          zero_mul, add_zero] at hh
        simp only [RCLike.ofReal_real_eq_id, id]
        rw [hh, add_comm]
      rankR := rank u j constTerm
      rankM := rank u j parameter
      rankS := rank u j variation
      rankN := rank u j mixed }
  refine ⟨P, fun x => ?_, fun x => ?_⟩
  · simp only [P, diag, dual_snd, fst_sum, fst_mul, sq]
  · simp only [Response.second, P, diag, dual_snd, dual_fst, fst_one, snd_one, mul_zero,
      sub_zero, mul_one, snd_sum, DualNumber.snd_mul]
    exact sum_congr rfl fun a _ => by ring

end Overlap

end Mbl.Probability
