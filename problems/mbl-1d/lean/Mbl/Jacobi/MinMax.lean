module

public import Mbl.Jacobi.Variations
public import Mbl.Localization.Modes

/-!
# Order and continuity of eigenvalues under diagonal perturbations

The ordered eigenvalues of two real symmetric matrices respect a
quadratic-form comparison. For a single-site change, all ordered
eigenvalues move in the same direction and by at most the magnitude of
the change. No simplicity assumption is needed.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function Module

namespace Mbl.Jacobi

variable {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ}

private lemma intersection (u v : I → I → ℝ) (S T : Finset I)
    (h : T.card < S.card) (hu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) :
    ∃ z : I → ℝ, z ≠ 0 ∧ (∀ a ∉ S, u a ⬝ᵥ z = 0) ∧ ∀ a ∈ T, v a ⬝ᵥ z = 0 := by
  let M := Matrix.of fun (a : T) (b : S) => v a ⬝ᵥ u b
  have hdim : finrank ℝ (T → ℝ) < finrank ℝ (S → ℝ) := by
    simpa [finrank_pi] using h
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hdim)
  let z : I → ℝ := ∑ b : S, f b • u b
  have hz (a : S) : u a ⬝ᵥ z = f a := by
    simp [z, dotProduct_sum, dotProduct_smul, hu, mul_ite]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro he
    apply hne
    ext a
    rw [← hz, he, dotProduct_zero, Pi.zero_apply]
  · intro a ha
    have hneq (b : S) : a ≠ b.val := by rintro rfl; exact ha b.property
    simp [z, dotProduct_sum, dotProduct_smul, hu, hneq]
  · intro a ha
    have he : M *ᵥ f = 0 := LinearMap.mem_ker.mp hf
    have hh := congrFun he ⟨a,ha⟩
    unfold z
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    change (∑ b : S, (v a ⬝ᵥ u b) * f b) = 0 at hh
    simpa only [mul_comm] using hh

private lemma quadratic (U : Localization.Modes A) (z : I → ℝ) :
    z ⬝ᵥ A *ᵥ z = ∑ a, U.energy a * (U.entry a ⬝ᵥ z) ^ 2 := by
  have hr := congrArg (fun v => z ⬝ᵥ A *ᵥ v) (Frame.reconstruct U.complete z)
  rw [← hr]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, U.eigen, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [dotProduct_comm z]
  ring

private lemma parseval (U : Localization.Modes A) (z : I → ℝ) :
    z ⬝ᵥ z = ∑ a, (U.entry a ⬝ᵥ z) ^ 2 := by
  have hr := congrArg (fun v => v ⬝ᵥ z) (Frame.reconstruct U.complete z)
  rw [← hr]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, sq]

/-- Real symmetric matrices are compared as quadratic forms. Labels in
the matrix spectral theorem use a fixed permutation of decreasing order. -/
theorem eigenvalue_le (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ)
    (h : ∀ z : I → ℝ, z ⬝ᵥ A *ᵥ z ≤ z ⬝ᵥ B *ᵥ z + c * (z ⬝ᵥ z)) (a : I) :
    hA.eigenvalues a ≤ hB.eigenvalues a + c := by
  let e : I ≃ Fin (Fintype.card I) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let S := univ.filter fun b => e b ≤ e a
  let T := univ.filter fun b => e b < e a
  have hcard : T.card < S.card := by
    refine card_lt_card (ssubset_def.mpr ⟨?_, ?_⟩)
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ b, (mem_filter.mp hb).2.le⟩
    · intro hs
      have hh : a ∈ S := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
      exact (lt_irrefl _ (mem_filter.mp (hs hh)).2)
  let U := Localization.spectral hA
  let V := Localization.spectral hB
  obtain ⟨z,hz,hzu,hzv⟩ := intersection U.entry V.entry S T hcard U.orthogonal
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (z i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  have hlo : U.energy a * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z := by
    rw [parseval U, quadratic U, mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ S
    · exact mul_le_mul_of_nonneg_right
        (hA.eigenvalues₀_antitone (mem_filter.mp hb).2) (sq_nonneg _)
    · rw [hzu _ hb, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
  have hhi : z ⬝ᵥ B *ᵥ z ≤ V.energy a * (z ⬝ᵥ z) := by
    rw [parseval V, quadratic V, mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ T
    · rw [hzv _ hb, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
    · have he : e a ≤ e b := le_of_not_gt fun hh => hb (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone he) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  exact hlo.trans ((h z).trans (add_le_add hhi le_rfl))

/-- Pointwise comparison of diagonals gives comparison of ordered levels. -/
theorem levels_le (hA : A.IsHermitian) {x y : I → ℝ} {c : ℝ}
    (h : ∀ i, x i ≤ y i + c) (a : I) :
    levels hA x a ≤ levels hA y a + c := by
  refine eigenvalue_le _ _ c ?_ a
  intro z
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, add_assoc]
  apply add_le_add_right
  simp only [dotProduct, mulVec_diagonal, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (z i))]

/-- For one-site changes every labelled level is 1-Lipschitz, including
at degeneracies. -/
theorem levels_update_bound (hA : A.IsHermitian) (x : I → ℝ) (i a : I) (s t : ℝ) :
    |levels hA (update x i s) a - levels hA (update x i t) a| ≤ |s - t| := by
  have h (s t : ℝ) : levels hA (update x i s) a ≤ levels hA (update x i t) a + |s - t| := by
    apply levels_le
    intro j
    by_cases hj : j = i
    · subst j
      rw [update_self, update_self]
      linarith [le_abs_self (s-t)]
    · rw [update_of_ne hj, update_of_ne hj]
      exact le_add_of_nonneg_right (abs_nonneg _)
  rw [abs_sub_le_iff]
  have ht := h t s
  rw [abs_sub_comm t] at ht
  constructor <;> linarith [h s t]

theorem levels_update_continuous (hA : A.IsHermitian) (x : I → ℝ) (i a : I) :
    Continuous fun t => levels hA (update x i t) a := by
  have h : LipschitzWith 1 (fun t => levels hA (update x i t) a) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using levels_update_bound hA x i a s t
  exact h.continuous

end Mbl.Jacobi
