import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The unitary-colligation bound (proof of lem:column)

Abstract form of the last paragraph of the proof of lem:column. On a complex Hilbert space let
`Φ` be an isometry and `P` an orthogonal projection, and put `A = PΦ`, `C = (1-P)Φ`. For `v` with
`P v = 0`, `|ζ| < 1` and a functional `Λ` with `|Λ z| ≤ K ‖z‖`:

`Σ_{m≥0} ζ^{m+1} Λ(C A^{m+1} v)` converges, and its sum has modulus `≤ 2 K ‖v‖`.

(In the manuscript's block notation `A^{m+1} v = A^m B v` and the sum is
`Σ_{m≥1} a_m ζ^m = ζ⟨w, C(1-ζA)^{-1}Bv⟩`.) The proof is the manuscript's: with
`y = Σ_m ζ^m A^m (Av)` one has `PΦ(ζy + v) = y`, so unitarity of the colligation gives
`‖ζ C y + C v‖ ≤ ‖v‖`, i.e. `‖H(ζ)‖ ≤ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped InnerProductSpace

namespace Kpz.CurrentBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma norm_clm_proj_le (P : E →L[ℂ] E) (hPP : ∀ x, P (P x) = P x)
    (hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h0 : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [hPs, map_sub, hPP, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (P x) (x - P x) h0
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg (P x), norm_nonneg x, norm_nonneg (x - P x)]

lemma norm_sub_proj_le (P : E →L[ℂ] E) (hPP : ∀ x, P (P x) = P x)
    (hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (x : E) : ‖x - P x‖ ≤ ‖x‖ := by
  have h0 : ⟪P x, x - P x⟫_ℂ = 0 := by
    rw [hPs, map_sub, hPP, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (P x) (x - P x) h0
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg (P x), norm_nonneg x, norm_nonneg (x - P x)]

lemma inner_proj_eq_zero (P : E →L[ℂ] E) (hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) {y w : E}
    (hy : P y = y) (hw : P w = 0) : ⟪y, w⟫_ℂ = 0 := by
  rw [← hy, hPs, hw, inner_zero_right]

/-- **The colligation bound** (proof of lem:column). -/
theorem colligation (Φ P : E →L[ℂ] E) (hΦ : ∀ x, ‖Φ x‖ = ‖x‖) (hPP : ∀ x, P (P x) = P x)
    (hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (Λ : E →L[ℂ] ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hΛ : ∀ z, ‖Λ z‖ ≤ K * ‖z‖) (v : E) (hv : P v = 0) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => ζ ^ (m + 1) *
        Λ (Φ ((P ∘L Φ)^[m + 1] v) - P (Φ ((P ∘L Φ)^[m + 1] v)))) g
      ∧ ‖g‖ ≤ 2 * K * ‖v‖ := by
  set A : E →L[ℂ] E := P ∘L Φ with hA
  set C : E →L[ℂ] E := Φ - P ∘L Φ with hC
  have hAapp : ∀ x, A x = P (Φ x) := fun x => rfl
  have hCapp : ∀ x, C x = Φ x - P (Φ x) := fun x => rfl
  have hAn : ∀ x, ‖A x‖ ≤ ‖x‖ := fun x => by
    rw [hAapp]; exact (norm_clm_proj_le P hPP hPs _).trans (hΦ x).le
  have hAiter : ∀ m x, ‖A^[m] x‖ ≤ ‖x‖ := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply']; exact (hAn _).trans (ih x)
  set u := A v with hu
  -- the resolvent vector `y = Σ ζ^m A^m u`
  have hsum : Summable (fun m : ℕ => ζ ^ m • A^[m] u) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => ‖ζ‖ ^ m * ‖u‖)
      ((summable_geometric_of_lt_one (norm_nonneg _) hζ).mul_right _) fun m => ?_
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hAiter m u) (by positivity)
  set y := ∑' m : ℕ, ζ ^ m • A^[m] u with hy
  have hy_sum : HasSum (fun m : ℕ => ζ ^ m • A^[m] u) y := hsum.hasSum
  -- `y = u + ζ A y`
  have hy_eq : y = u + ζ • A y := by
    have h1 : HasSum (fun m : ℕ => ζ ^ (m + 1) • A^[m + 1] u) (ζ • A y) := by
      have := (hy_sum.mapL A).const_smul ζ
      refine this.congr_fun fun m => ?_
      simp only [Function.iterate_succ_apply', map_smul, smul_smul, pow_succ]
      rw [mul_comm]
    have h2 := (hasSum_nat_add_iff' (f := fun m : ℕ => ζ ^ m • A^[m] u) 1).mpr hy_sum
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      Function.iterate_zero, id] at h2
    have := h2.unique h1
    rw [← this]; abel
  -- `P y = y`
  have hPA : ∀ x, P (A x) = A x := fun x => by rw [hAapp, hPP]
  have hPy : P y = y := by
    have h1 := hy_sum.mapL P
    refine h1.unique (hy_sum.congr_fun fun m => ?_)
    rw [map_smul]
    congr 1
    rw [hu, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hPA]
  -- the series of the statement
  have hser : HasSum (fun m : ℕ => ζ ^ (m + 1) *
      Λ (Φ ((P ∘L Φ)^[m + 1] v) - P (Φ ((P ∘L Φ)^[m + 1] v)))) (ζ * Λ (C y)) := by
    have := ((hy_sum.mapL C).mapL Λ).mul_left ζ
    refine this.congr_fun fun m => ?_
    rw [map_smul, map_smul, smul_eq_mul, hCapp, hu, ← Function.iterate_succ_apply, pow_succ]
    ring
  refine ⟨_, hser, ?_⟩
  -- the colligation is unitary: `‖ζ C y + C v‖ ≤ ‖v‖`
  have hPC : ∀ x, P (C x) = 0 := fun x => by rw [hCapp, map_sub, hPP, sub_self]
  have hPz : P (Φ (ζ • y + v)) = y := by
    rw [map_add, map_smul, map_add, map_smul, ← hAapp, ← hAapp, ← hu]
    conv_rhs => rw [hy_eq]
    abel
  have hCz : C (ζ • y + v) = ζ • C y + C v := by rw [map_add, map_smul]
  have hsplit : Φ (ζ • y + v) = y + (ζ • C y + C v) := by
    rw [← hCz, hCapp, hPz]; abel
  have hPw : P (ζ • C y + C v) = 0 := by rw [map_add, map_smul, hPC, hPC, smul_zero, add_zero]
  have n1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (ζ • C y + C v)
    (inner_proj_eq_zero P hPs hPy hPw)
  have hPzy : P (ζ • y) = ζ • y := by rw [map_smul, hPy]
  have n2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (ζ • y) v
    (inner_proj_eq_zero P hPs hPzy hv)
  rw [← hsplit, hΦ] at n1
  have hzy : ‖ζ • y‖ ≤ ‖y‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hζ.le
  have hw : ‖ζ • C y + C v‖ ≤ ‖v‖ := by
    have : ‖ζ • C y + C v‖ * ‖ζ • C y + C v‖ ≤ ‖v‖ * ‖v‖ := by
      nlinarith [norm_nonneg (ζ • y), norm_nonneg y]
    nlinarith [norm_nonneg (ζ • C y + C v), norm_nonneg v]
  have hCv : ‖C v‖ ≤ ‖v‖ := by
    rw [hCapp]; exact (norm_sub_proj_le P hPP hPs _).trans (hΦ v).le
  have hzC : ‖ζ • C y‖ ≤ 2 * ‖v‖ := by
    have e : ζ • C y = (ζ • C y + C v) - C v := by abel
    rw [e]
    linarith [norm_sub_le (ζ • C y + C v) (C v)]
  rw [← smul_eq_mul, ← map_smul]
  calc ‖Λ (ζ • C y)‖ ≤ K * ‖ζ • C y‖ := hΛ _
    _ ≤ K * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hzC hK
    _ = 2 * K * ‖v‖ := by ring

end Kpz.CurrentBound
