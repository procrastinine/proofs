module

public import Mbl.Localization.DeletionTest

/-!
# From a deleted spectral gap to an inverse bound

Expanding in an orthonormal basis gives a quantitative lower bound on
the defect of any vector at a distance from the spectrum. This is used
on the interval with the measured spin removed, where a low-residual
difference of two modes must be small.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {S : Finset I} {i : I}
    {A H : Matrix I I ℝ} {x u : I → ℝ} {z δ η : ℝ}

namespace Modes

/-- Parseval identity in a real orthonormal eigenbasis. -/
theorem parseval (U : Modes H) (u : I → ℝ) :
    ∑ a, (U.entry a ⬝ᵥ u) ^ 2 = ∑ i, u i ^ 2 := by
  have h (i : I) : ∑ a, U.entry a i * (U.entry a ⬝ᵥ u) = u i := by
    simp only [dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, U.complete, ite_mul]
  calc
    _ = ∑ a, ∑ i, u i * (U.entry a i * (U.entry a ⬝ᵥ u)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul, sq]
      exact congrArg (· * (U.entry a ⬝ᵥ u)) (dotProduct_comm _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h, sq]

theorem inverse_bound (U : Modes H) (ha : H.IsHermitian) (hδ : 0 ≤ δ)
    (hg : ∀ a, δ ≤ |z - U.energy a|) (u : I → ℝ) :
    δ ^ 2 * ∑ i, u i ^ 2 ≤ ∑ i, ((H *ᵥ u - z • u) i) ^ 2 := by
  rw [← U.parseval u, ← U.parseval (H *ᵥ u - z • u), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have he : U.entry a ⬝ᵥ (H *ᵥ u - z • u) = (U.energy a - z) * (U.entry a ⬝ᵥ u) := by
    rw [dotProduct_sub, dotProduct_mulVec, ← Matrix.mulVec_transpose, ha.isSymm.eq, U.eigen,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_mul]
  rw [he, mul_pow, ← sq_abs (U.energy a - z), abs_sub_comm (U.energy a)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hg a) 2) (sq_nonneg _)

end Modes

/-- A bound for the absolute amplitude on an arbitrary set in terms of
a uniform residual there and a spectral separation. -/
theorem inverse_sum (ha : A.IsHermitian) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hg : ∀ w, principal A S x w = 0 → δ ≤ |z - w|)
    (he : Approximate A S x z u η) :
    δ * (∑ i ∈ S, |u i|) ≤ S.card * η := by
  let H := (A + diagonal x).submatrix (fun i : S => i.val) (fun i : S => i.val)
  let v := fun i : S => u i
  have hh : H.IsHermitian := (ha.add (Matrix.isHermitian_diagonal _)).submatrix _
  let U := spectral hh
  have hg' (a : S) : δ ≤ |z - U.energy a| := by
    apply hg
    rw [principal_eq]
    change H.charpoly.eval (hh.eigenvalues a) = 0
    rw [hh.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp
  have hr (i : S) : |(H *ᵥ v - z • v) i| ≤ η := by
    have hid : (H *ᵥ v - z • v) i = residual A S x z u i := by
      change (∑ j : S, (A + diagonal x) i j * u j) - z * u i = _
      rw [Finset.sum_coe_sort S (fun j => (A + diagonal x) i j * u j)]
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      have hd : ∑ j ∈ S, (diagonal x) i j * u j = x i * u i := by
        rw [Finset.sum_eq_single_of_mem i.val i.prop, Matrix.diagonal_apply_eq]
        intro j _ hj
        rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
      rw [hd, residual]
      ring
    rw [hid]
    exact he i i.prop
  have hb : δ ^ 2 * (∑ i ∈ S, u i ^ 2) ≤ S.card * η ^ 2 := by
    rw [← Finset.sum_coe_sort]
    refine (U.inverse_bound hh hδ hg' v).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (show ∑ _i : S, η ^ 2 = S.card * η ^ 2 by simp)
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hr i) 2)
  have hc : (∑ i ∈ S, |u i|) ^ 2 ≤ S.card * (∑ i ∈ S, u i ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |u i|)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg δ)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq (by ring)

/-- If the deleted-level test fails to find a resonance, the spectrum
after deletion is separated from the concentrated mode's energy. -/
theorem Approximate.separated (ha : Approximate A S x z u η) (hη : η ≤ δ)
    (hc : 1 / 2 ≤ |u i|) (hs : ∑ k ∈ S, |u k| ≤ 2) (hu : ∀ k, |u k| ≤ 1)
    (hn : ¬ NearMinor A S i (2 * δ) x) :
    ∀ w, principal A (S.erase i) x w = 0 → δ ≤ |z - w| := by
  intro w hw
  refine le_of_not_gt fun he => hn ⟨w, hw, u, hc, hs, fun k hk => ?_⟩
  exact (ha.change he.le hu k hk).trans (by linarith)

end Mbl.Localization
