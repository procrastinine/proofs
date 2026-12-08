import Kpz.CurrentBound.Create

/-!
# The Schur test (lem:schur)

* `schur_test` (lem:schur): for families `(P_α)`, `(P'_β)` of mutually orthogonal
  orthogonal projections and blocks `M_βα` with `‖M_βα x‖ ≤ m_βα ‖x‖`,
  `‖Σ_{α,β} P'_β M_βα P_α x‖ ≤ A^{1/2} B^{1/2} ‖x‖` whenever `Σ_β m_βα ≤ A` for all `α` and
  `Σ_α m_βα ≤ B` for all `β` (so in particular for `A = sup_α Σ_β m_βα`, `B = sup_β Σ_α m_βα`).
* `schur_vec`: the form used in the block estimate: inputs are given only through norms
  `a_α` with `Σ a_α² ≤ ‖x‖²` (Bessel), and the outputs `Σ_α y_βα` are pairwise orthogonal.
* `schur_hn`: `schur_vec` for matrices with the Hilbert–Schmidt norm `hn`.
-/

noncomputable section

open Matrix Finset
open scoped InnerProductSpace

namespace Kpz.CurrentBound

open Kpz.Lax

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pythagoras for finitely many pairwise orthogonal vectors. -/
lemma norm_sum_sq_orth {κ : Type*} (t : Finset κ) (w : κ → E)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪w i, w j⟫_ℂ = 0) :
    ‖∑ i ∈ t, w i‖ ^ 2 = ∑ i ∈ t, ‖w i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum]
  have : ∀ i ∈ t, ∑ j ∈ t, ⟪w i, w j⟫_ℂ = ⟪w i, w i⟫_ℂ := fun i hi =>
    Finset.sum_eq_single_of_mem i hi (fun j hj hji => h i hi j hj (Ne.symm hji))
  rw [Finset.sum_congr rfl this, map_sum]
  exact Finset.sum_congr rfl fun i _ => (@norm_sq_eq_re_inner ℂ _ _ _ _ (w i)).symm

/-- A symmetric idempotent is a contraction. -/
lemma norm_proj_le (P : E →ₗ[ℂ] E) (hP : P.IsSymmetric) (hPP : P ∘ₗ P = P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have h : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    rw [@norm_sq_eq_re_inner ℂ, hP, show P (P x) = P x from LinearMap.congr_fun hPP x]
    exact (re_inner_le_norm _ _)
  rcases (norm_nonneg (P x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- Bessel's inequality for mutually orthogonal orthogonal projections. -/
lemma bessel_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → E →ₗ[ℂ] E)
    (hP : ∀ α, (P α).IsSymmetric) (hPP : ∀ α α', P α ∘ₗ P α' = if α = α' then P α else 0)
    (x : E) : ∑ α, ‖P α x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set Q : E →ₗ[ℂ] E := ∑ α, P α with hQ
  have hQs : Q.IsSymmetric := by
    intro u v
    simp only [hQ, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun α _ => hP α u v
  have hQQ : Q ∘ₗ Q = Q := by
    ext u
    simp only [hQ, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · rw [show P α (P α u) = (P α ∘ₗ P α) u from rfl, hPP, if_pos rfl]
    · intro α' _ h
      rw [← LinearMap.comp_apply, hPP, if_neg h]
      simp
    · simp
  have horth : ∀ α ∈ (univ : Finset ι), ∀ α' ∈ (univ : Finset ι), α ≠ α' →
      ⟪P α x, P α' x⟫_ℂ = 0 := by
    intro α _ α' _ h
    rw [hP α, show P α (P α' x) = (P α ∘ₗ P α') x from rfl, hPP, if_neg h]
    simp
  rw [← norm_sum_sq_orth _ _ horth]
  have : ∑ α, P α x = Q x := by simp [hQ]
  rw [this]
  have := norm_proj_le Q hQs hQQ x
  gcongr

theorem schur_vec {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ)
    (y : κ → ι → E) (M : κ → ι → ℝ) (A B : ℝ) (hB0 : 0 ≤ B)
    (hM : ∀ β α, 0 ≤ M β α) (hy : ∀ β α, ‖y β α‖ ≤ M β α * a α)
    (hA : ∀ α, ∑ β, M β α ≤ A) (hB : ∀ β, ∑ α, M β α ≤ B)
    (horth : ∀ β β', β ≠ β' → ⟪∑ α, y β α, ∑ α, y β' α⟫_ℂ = 0) :
    ‖∑ β, ∑ α, y β α‖ ^ 2 ≤ A * B * ∑ α, a α ^ 2 := by
  rw [norm_sum_sq_orth _ _ (fun i _ j _ hij => horth i j hij)]
  calc ∑ β, ‖∑ α, y β α‖ ^ 2 ≤ ∑ β, (∑ α, M β α * a α) ^ 2 := by
        gcongr with β
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => hy β α)
    _ ≤ ∑ β, (∑ α, M β α) * ∑ α, M β α * a α ^ 2 := by
        gcongr with β
        exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun α _ => hM β α)
          (fun α _ => mul_nonneg (hM β α) (sq_nonneg _)) (fun α _ => by ring)
    _ ≤ ∑ β, B * ∑ α, M β α * a α ^ 2 := by
        gcongr with β
        · exact Finset.sum_nonneg fun α _ => mul_nonneg (hM β α) (sq_nonneg _)
        · exact hB β
    _ = B * ∑ α, (∑ β, M β α) * a α ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ B * ∑ α, A * a α ^ 2 := by
        gcongr with α; exact hA α
    _ = A * B * ∑ α, a α ^ 2 := by rw [← Finset.mul_sum]; ring

/-- **lem:schur**. -/
theorem schur_test {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : ι → E →ₗ[ℂ] E) (P' : κ → E →ₗ[ℂ] E)
    (hP : ∀ α, (P α).IsSymmetric) (hPP : ∀ α α', P α ∘ₗ P α' = if α = α' then P α else 0)
    (hP' : ∀ β, (P' β).IsSymmetric) (hPP' : ∀ β β', P' β ∘ₗ P' β' = if β = β' then P' β else 0)
    (Mba : κ → ι → E →ₗ[ℂ] E) (m : κ → ι → ℝ) (hm : ∀ β α, 0 ≤ m β α)
    (hM : ∀ β α x, ‖Mba β α x‖ ≤ m β α * ‖x‖) (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ α, ∑ β, m β α ≤ A) (hB : ∀ β, ∑ α, m β α ≤ B) (x : E) :
    ‖∑ β, ∑ α, P' β (Mba β α (P α x))‖ ≤ Real.sqrt A * Real.sqrt B * ‖x‖ := by
  have hP'1 : ∀ β, P' β ∘ₗ P' β = P' β := fun β => by rw [hPP', if_pos rfl]
  have h := schur_vec (fun α => ‖P α x‖)
    (fun β α => P' β (Mba β α (P α x))) m A B hB0 hm
    (fun β α => (norm_proj_le _ (hP' β) (hP'1 β) _).trans (hM β α _)) hA hB (by
      intro β β' hne
      rw [← map_sum, ← map_sum, hP' β, show P' β (P' β' _) = (P' β ∘ₗ P' β') _ from rfl,
        hPP', if_neg hne]
      simp)
  have hb := bessel_proj P hP hPP x
  have h2 : ‖∑ β, ∑ α, P' β (Mba β α (P α x))‖ ^ 2 ≤ (Real.sqrt A * Real.sqrt B * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    exact h.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hA0 hB0))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end General

section Matrices

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma hn_sum_sq_orth {κ : Type*} (t : Finset κ) (w : κ → Matrix m m ℂ)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → trace ((w i)ᴴ * w j) = 0) :
    hn (∑ i ∈ t, w i) ^ 2 = ∑ i ∈ t, hn (w i) ^ 2 := by
  unfold hn
  rw [map_sum]
  exact norm_sum_sq_orth t _ (fun i hi j hj hij => by rw [inner_hsEquiv]; exact h i hi j hj hij)

theorem schur_hn {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ)
    (y : κ → ι → Matrix m m ℂ) (M : κ → ι → ℝ) (A B : ℝ) (hB0 : 0 ≤ B)
    (hM : ∀ β α, 0 ≤ M β α) (hy : ∀ β α, hn (y β α) ≤ M β α * a α)
    (hA : ∀ α, ∑ β, M β α ≤ A) (hB : ∀ β, ∑ α, M β α ≤ B)
    (horth : ∀ β β', β ≠ β' → trace ((∑ α, y β α)ᴴ * ∑ α, y β' α) = 0) :
    hn (∑ β, ∑ α, y β α) ^ 2 ≤ A * B * ∑ α, a α ^ 2 := by
  have h := schur_vec (E := EuclideanSpace ℂ (m × m)) a (fun β α => hsEquiv (y β α)) M A B
    hB0 hM hy hA hB (by
      intro β β' hne
      rw [← map_sum, ← map_sum, inner_hsEquiv]
      exact horth β β' hne)
  unfold hn
  simpa only [map_sum] using h

end Matrices

end Kpz.CurrentBound
