import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A cubic polynomial of approximate eigenvectors

A vector polynomial of degree three is evaluated at three positive points
and at their negatives. At each pair of opposite points its values are
approximate eigenvectors of one contraction, and the three eigenvalues are
different. The even part of the polynomial takes its values in the span of
two vectors, so a relation between three eigenvectors forces all of them to
be small. The same argument applies to the odd part. All coefficients are
therefore bounded by the error in the eigenvector equations.
-/

noncomputable section

namespace Kpz.ThermalPressure.Kernel

variable {E : Type} [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) (C : E →ₗ[ℂ] E)

/-- The constant for a relation between three approximate eigenvectors. -/
def relationCost (α β k₁ k₂ k₃ : ℂ) : ℝ :=
  ((1+‖k₂‖)*(1+‖α‖+‖β‖) + ‖α*(k₁-k₃)‖ + ‖β*(k₂-k₃)‖) / ‖α*(k₁-k₃)*(k₁-k₂)‖

variable {p C}

/-- Two approximate eigenvectors with a combination that is a third one. -/
lemma relation_small (hC : ∀ x, p (C x) ≤ p x) {a b : E} {α β k₁ k₂ k₃ : ℂ} {δ : ℝ}
    (hα : α ≠ 0) (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (ha : p (C a - k₁ • a) ≤ δ)
    (hb : p (C b - k₂ • b) ≤ δ) (hc : p (C (α•a+β•b) - k₃ • (α•a+β•b)) ≤ δ) :
    p a ≤ relationCost α β k₁ k₂ k₃ * δ := by
  have hδ : 0 ≤ δ := (apply_nonneg p _).trans ha
  set u := C a - k₁ • a with hu
  set v := C b - k₂ • b with hv
  set w := (α*(k₁-k₃)) • a + (β*(k₂-k₃)) • b with hw
  have e₁ : w = (C (α•a+β•b) - k₃ • (α•a+β•b)) - α•u - β•v := by
    rw [hw,hu,hv,map_add,map_smul,map_smul]; module
  have b₁ : p w ≤ (1+‖α‖+‖β‖)*δ := by
    rw [e₁]
    have h₁ := map_smul_eq_mul p α u
    have h₂ := map_smul_eq_mul p β v
    have h₃ := mul_le_mul_of_nonneg_left ha (norm_nonneg α)
    have h₄ := mul_le_mul_of_nonneg_left hb (norm_nonneg β)
    have h₅ := map_sub_le_add p ((C (α•a+β•b) - k₃ • (α•a+β•b)) - α•u) (β•v)
    have h₆ := map_sub_le_add p (C (α•a+β•b) - k₃ • (α•a+β•b)) (α•u)
    linarith
  have e₂ : (α*(k₁-k₃)*(k₁-k₂)) • a =
      (C w - k₂ • w) - (α*(k₁-k₃)) • u - (β*(k₂-k₃)) • v := by
    rw [hw,hu,hv,map_add,map_smul,map_smul]; module
  have b₂ : ‖α*(k₁-k₃)*(k₁-k₂)‖ * p a ≤
      ((1+‖k₂‖)*(1+‖α‖+‖β‖) + ‖α*(k₁-k₃)‖ + ‖β*(k₂-k₃)‖) * δ := by
    rw [← map_smul_eq_mul p,e₂]
    have h₁ := map_smul_eq_mul p (α*(k₁-k₃)) u
    have h₂ := map_smul_eq_mul p (β*(k₂-k₃)) v
    have h₃ := mul_le_mul_of_nonneg_left ha (norm_nonneg (α*(k₁-k₃)))
    have h₄ := mul_le_mul_of_nonneg_left hb (norm_nonneg (β*(k₂-k₃)))
    have h₅ := map_sub_le_add p ((C w - k₂ • w) - (α*(k₁-k₃)) • u) ((β*(k₂-k₃)) • v)
    have h₆ := map_sub_le_add p (C w - k₂ • w) ((α*(k₁-k₃)) • u)
    have h₇ := map_sub_le_add p (C w) (k₂ • w)
    have h₈ := map_smul_eq_mul p k₂ w
    have h₉ := mul_le_mul_of_nonneg_left b₁ (show 0 ≤ 1+‖k₂‖ by positivity)
    have h₀ := hC w
    linarith
  have hn : 0 < ‖α*(k₁-k₃)*(k₁-k₂)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hα (sub_ne_zero.mpr h₁₃)) (sub_ne_zero.mpr h₁₂))
  rw [relationCost,div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm (p a)]
  exact b₂

/-- A cubic polynomial with vector coefficients. -/
def cubic (P : Fin 4 → E) (v : ℝ) : E :=
  P 0 + (v:ℂ) • P 1 + ((v:ℂ)^2) • P 2 + ((v:ℂ)^3) • P 3

/-- The coefficients are bounded by the errors at six points. -/
theorem cubic_small {x : Fin 3 → ℝ} {k : Fin 3 → ℂ} (hx : ∀ i, 0 < x i)
    (hi : Function.Injective x) (hk : Function.Injective k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) (C : E →ₗ[ℂ] E),
      (∀ y, p (C y) ≤ p y) → ∀ (P : Fin 4 → E) (δ : ℝ),
      (∀ i, p (C (cubic P (x i)) - k i • cubic P (x i)) ≤ δ ∧
        p (C (cubic P (-x i)) - k i • cubic P (-x i)) ≤ δ) → ∀ j, p (P j) ≤ K * δ := by
  have hs (i j : Fin 3) (h : i ≠ j) : ((x i:ℂ))^2 - ((x j:ℂ))^2 ≠ 0 := by
    intro he
    have h₁ : (x i)^2 = (x j)^2 := by
      have := sub_eq_zero.mp he
      exact_mod_cast this
    exact h (hi ((sq_eq_sq₀ (hx i).le (hx j).le).mp h₁))
  let D : ℂ := (x 0:ℂ)^2 - (x 1:ℂ)^2
  have hD : D ≠ 0 := hs 0 1 (by decide)
  let α : ℂ := ((x 2:ℂ)^2-(x 1:ℂ)^2)/D
  let β : ℂ := ((x 0:ℂ)^2-(x 2:ℂ)^2)/D
  have hα : α ≠ 0 := div_ne_zero (hs 2 1 (by decide)) hD
  have hβ : β ≠ 0 := div_ne_zero (hs 0 2 (by decide)) hD
  have h₁ : α + β = 1 := by
    simp only [α,β]
    rw [← add_div,div_eq_one_iff_eq hD]
    ring
  have h₂ : α * (x 0:ℂ)^2 + β * (x 1:ℂ)^2 = (x 2:ℂ)^2 := by
    simp only [α,β]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hD]
    ring
  have hk' (i j : Fin 3) (h : i ≠ j) : k i ≠ k j := fun he => h (hk he)
  let K₀ := relationCost α β (k 0) (k 1) (k 2)
  let K₁ := relationCost β α (k 1) (k 0) (k 2)
  have n₀ : 0 ≤ K₀ := by unfold K₀ relationCost; positivity
  have n₁ : 0 ≤ K₁ := by unfold K₁ relationCost; positivity
  let T := 1 + ∑ i, (x i)⁻¹
  have hT : ∀ i, (x i)⁻¹ ≤ T := fun i => by
    have := Finset.single_le_sum (f:=fun i => (x i)⁻¹) (fun j _ => (inv_pos.mpr (hx j)).le)
      (Finset.mem_univ i)
    simp only [T]; linarith
  have hT₁ : 1 ≤ T := by
    have := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (x i)⁻¹) fun j _ => (inv_pos.mpr (hx j)).le
    simp only [T]; linarith
  let W := (K₀+K₁)*T
  have hW : 0 ≤ W := by unfold W; positivity
  let K := W + (1+‖(x 0:ℂ)^2‖) * (2*W/‖D‖)
  have hKW : W ≤ K := by unfold K; linarith [show 0 ≤ (1+‖(x 0:ℂ)^2‖) * (2*W/‖D‖) by positivity]
  refine ⟨K,hW.trans hKW,?_⟩
  intro E _ _ p C hC P δ h
  have hδ : 0 ≤ δ := (apply_nonneg p _).trans (h 0).1
  -- a pair of coefficients with the same parity
  have key (A B : E) (he : ∀ i, p (C (A + ((x i:ℂ)^2) • B) - k i • (A + ((x i:ℂ)^2) • B)) ≤ T*δ) :
      p A ≤ K*δ ∧ p B ≤ K*δ := by
    have hc : α • (A + ((x 0:ℂ)^2) • B) + β • (A + ((x 1:ℂ)^2) • B) = A + ((x 2:ℂ)^2) • B := by
      rw [← h₂]
      calc
        _ = (α+β) • A + (α * (x 0:ℂ)^2 + β * (x 1:ℂ)^2) • B := by module
        _ = _ := by rw [h₁,one_smul]
    have a₀ := relation_small hC hα (hk' 0 1 (by decide)) (hk' 0 2 (by decide)) (he 0) (he 1)
      (by rw [hc]; exact he 2)
    have a₁ := relation_small hC hβ (hk' 1 0 (by decide)) (hk' 1 2 (by decide)) (he 1) (he 0)
      (by rw [add_comm,hc]; exact he 2)
    have hTδ : 0 ≤ T*δ := mul_nonneg (by linarith) hδ
    have w₀ : p (A + ((x 0:ℂ)^2) • B) ≤ W*δ := a₀.trans (by
      change K₀*(T*δ) ≤ (K₀+K₁)*T*δ
      nlinarith [mul_nonneg n₁ hTδ])
    have w₁ : p (A + ((x 1:ℂ)^2) • B) ≤ W*δ := a₁.trans (by
      change K₁*(T*δ) ≤ (K₀+K₁)*T*δ
      nlinarith [mul_nonneg n₀ hTδ])
    have hB : p B ≤ (2*W/‖D‖)*δ := by
      have e : D • B = (A + ((x 0:ℂ)^2) • B) - (A + ((x 1:ℂ)^2) • B) := by
        simp only [D]; module
      have := map_sub_le_add p (A + ((x 0:ℂ)^2) • B) (A + ((x 1:ℂ)^2) • B)
      rw [← e,map_smul_eq_mul] at this
      rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr hD)]
      linarith
    have hA : p A ≤ W*δ + ‖(x 0:ℂ)^2‖*((2*W/‖D‖)*δ) := by
      have := map_sub_le_add p (A + ((x 0:ℂ)^2) • B) (((x 0:ℂ)^2) • B)
      rw [add_sub_cancel_right,map_smul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left hB (norm_nonneg ((x 0:ℂ)^2))
      linarith
    have m₁ : 0 ≤ W*δ := mul_nonneg hW hδ
    have m₂ : 0 ≤ (2*W/‖D‖)*δ := mul_nonneg (by positivity) hδ
    have m₃ : 0 ≤ ‖(x 0:ℂ)^2‖*((2*W/‖D‖)*δ) := mul_nonneg (norm_nonneg _) m₂
    have hK : K*δ = W*δ + (2*W/‖D‖)*δ + ‖(x 0:ℂ)^2‖*((2*W/‖D‖)*δ) := by unfold K; ring
    rw [hK]
    exact ⟨by linarith,by linarith⟩
  have even := key (P 0) (P 2) fun i => by
    have e : C (P 0 + ((x i:ℂ)^2) • P 2) - k i • (P 0 + ((x i:ℂ)^2) • P 2) =
        (1/2:ℂ) • ((C (cubic P (x i)) - k i • cubic P (x i)) +
          (C (cubic P (-x i)) - k i • cubic P (-x i))) := by
      simp only [cubic,map_add,map_smul,Complex.ofReal_neg]; module
    rw [e,map_smul_eq_mul]
    have := map_add_le_add p (C (cubic P (x i)) - k i • cubic P (x i))
      (C (cubic P (-x i)) - k i • cubic P (-x i))
    have hn : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [hn]
    have h₃ := (h i).1
    have h₄ := (h i).2
    have : δ ≤ T*δ := le_mul_of_one_le_left hδ hT₁
    linarith
  have odd := key (P 1) (P 3) fun i => by
    have hxi : (x i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx i).ne'
    have e : C (P 1 + ((x i:ℂ)^2) • P 3) - k i • (P 1 + ((x i:ℂ)^2) • P 3) =
        ((x i:ℂ)⁻¹/2) • ((C (cubic P (x i)) - k i • cubic P (x i)) -
          (C (cubic P (-x i)) - k i • cubic P (-x i))) := by
      have hc : cubic P (x i) - cubic P (-x i) = (2*(x i:ℂ)) • (P 1 + ((x i:ℂ)^2) • P 3) := by
        simp only [cubic,Complex.ofReal_neg]; module
      have hc' : (C (cubic P (x i)) - k i • cubic P (x i)) - (C (cubic P (-x i)) - k i • cubic P (-x i)) =
          (2*(x i:ℂ)) • (C (P 1 + ((x i:ℂ)^2) • P 3) - k i • (P 1 + ((x i:ℂ)^2) • P 3)) := by
        rw [smul_sub,← map_smul,smul_comm (2*(x i:ℂ)) (k i),← hc,map_sub]; module
      rw [hc',smul_smul,show (x i:ℂ)⁻¹/2*(2*(x i:ℂ)) = 1 by field_simp,one_smul]
    rw [e,map_smul_eq_mul]
    have h₀ := map_sub_le_add p (C (cubic P (x i)) - k i • cubic P (x i))
      (C (cubic P (-x i)) - k i • cubic P (-x i))
    have hn : ‖(x i:ℂ)⁻¹/2‖ = (x i)⁻¹/2 := by
      rw [norm_div,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hx i)]; norm_num
    rw [hn]
    have h₃ := (h i).1
    have h₄ := (h i).2
    have hp := inv_pos.mpr (hx i)
    calc
      _ ≤ (x i)⁻¹/2 * (2*δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (x i)⁻¹*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hT i) hδ
  intro j
  fin_cases j
  · exact even.1
  · exact odd.1
  · exact even.2
  · exact odd.2

end Kpz.ThermalPressure.Kernel
