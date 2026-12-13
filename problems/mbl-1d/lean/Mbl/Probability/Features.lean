module

public import Mbl.Probability.Events

/-!
# Detecting two nearby levels by local measurements

A measurement with outcomes b sends each normalized state x to a family
of vectors f b x whose squared norms sum to one. Think of b as the result of
measuring an interior basis and of f b x as the remaining exterior vector.
If the exterior vectors of two states are nearly parallel at each outcome,
their total overlap with suitable one-dimensional subspaces exceeds one.
Either a probability difference or a transition must then be visible.

The one-dimensional subspace may vary with the outcome and with the pair.
In particular a common exterior in a product approximation suffices.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Mbl.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Rayleigh quotient bound for the two-by-two Gram matrix. -/
private lemma pair_norm_le (x y : E) (a b : ℂ) :
    ‖a • x + b • y‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (max (‖x‖ ^ 2) (‖y‖ ^ 2) + ‖⟪x, y⟫_ℂ‖) := by
  have hcross :
      2 * RCLike.re ⟪a • x, b • y⟫_ℂ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖⟪x, y⟫_ℂ‖ := by
    refine (mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (norm_nonneg _)
  have hx := mul_le_mul_of_nonneg_left (le_max_left (‖x‖ ^ 2) (‖y‖ ^ 2)) (sq_nonneg ‖a‖)
  have hy := mul_le_mul_of_nonneg_left (le_max_right (‖x‖ ^ 2) (‖y‖ ^ 2)) (sq_nonneg ‖b‖)
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, mul_pow, mul_pow]
  linarith

/-- The total squared overlap of two vectors with one line is bounded by
the larger squared norm plus the absolute value of the transition. -/
theorem predicted_mass (x y z : E) (hz : ‖z‖ = 1) :
    ‖⟪x, z⟫_ℂ‖ ^ 2 + ‖⟪y, z⟫_ℂ‖ ^ 2 ≤
      max (‖x‖ ^ 2) (‖y‖ ^ 2) + ‖⟪x, y⟫_ℂ‖ := by
  let a := ⟪x, z⟫_ℂ
  let b := ⟪y, z⟫_ℂ
  let m := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have hm : 0 ≤ m := by unfold m; positivity
  have hs (u : E) : ⟪z, ⟪u, z⟫_ℂ • u⟫_ℂ = ((‖⟪u, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm z u, Complex.mul_conj, Complex.sq_norm]
  have hl := norm_inner_le_norm (𝕜 := ℂ) z (a • x + b • y)
  rw [inner_add_right, hs x, hs y, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm, hz, one_mul] at hl
  change m ≤ _
  rcases hm.eq_or_lt with he | hp
  · rw [← he]
    exact add_nonneg (le_max_of_le_left (sq_nonneg _)) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  rw [← sq]
  exact ((sq_le_sq₀ hm (norm_nonneg _)).mpr hl).trans (pair_norm_le _ _ _ _)

private lemma mass_bound (x y z : E) (hz : ‖z‖ = 1) {r : ℝ}
    (hd : ‖⟪x, x⟫_ℂ - ⟪y, y⟫_ℂ‖ ≤ r) (ht : ‖⟪x, y⟫_ℂ‖ ≤ r) :
    2 * (‖⟪x, z⟫_ℂ‖ ^ 2 + ‖⟪y, z⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + 3 * r := by
  have hh := (RCLike.abs_re_le_norm _).trans hd
  rw [map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq, abs_le] at hh
  have h := predicted_mass x y z hz
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hle | hle
  · rw [max_eq_right hle] at h
    linarith
  · rw [max_eq_left hle] at h
    linarith

/-- Comparison with an arbitrary approximation on the line through z. -/
lemma mass_deficit_le (x z : E) (hz : ‖z‖ = 1) (u : ℂ) :
    ‖x‖ ^ 2 - ‖⟪x, z⟫_ℂ‖ ^ 2 ≤ ‖x - u • z‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hz, mul_one]
  have h := RCLike.re_le_norm (u * ⟪x, z⟫_ℂ)
  rw [norm_mul] at h
  linarith [two_mul_le_add_sq ‖u‖ ‖⟪x, z⟫_ℂ‖]

variable {ι I σ : Type*} [Fintype ι] [Fintype I] [Fintype σ]

/-- Measurement probabilities sum to one, and the corresponding effects
have expansions in the tested directions, modulo scalar matrices. -/
def MeasuredBy (B : I → Matrix ι ι ℂ) (f : σ → (ι → ℂ) → E) (K : ℝ) : Prop :=
  (∀ x : ι → ℂ, star x ⬝ᵥ x = 1 → (∑ b, ‖f b x‖ ^ 2) = 1) ∧
  ∀ b : σ, ∃ (r : ℂ) (c : I → ℂ), (∑ i, ‖c i‖) ≤ K ∧
    ∀ x y, ⟪f b x, f b y⟫_ℂ =
      r * (star x ⬝ᵥ y) + ∑ i, c i * elem x (B i) y

/-- For each outcome b, one line captures a total squared mass of the two
states. Summed over b, this mass must exceed one by at least ξ. -/
def Captured (f : σ → (ι → ℂ) → E) (x y : ι → ℂ) (ξ : ℝ) : Prop :=
  ∃ z : σ → E, (∀ b, ‖z b‖ = 1) ∧ 1 + ξ ≤
    ∑ b, (‖⟪f b x, z b⟫_ℂ‖ ^ 2 + ‖⟪f b y, z b⟫_ℂ‖ ^ 2)

private lemma weighted_bound (c a : I → ℂ) {K η : ℝ} (hK : (∑ i, ‖c i‖) ≤ K)
    (hη : 0 ≤ η) (hb : ∀ i, ‖a i‖ ≤ η) :
    ‖∑ i, c i * a i‖ ≤ K * η := by
  calc
    _ ≤ ∑ i, ‖c i * a i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * η := sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ ≤ K * η := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hK hη

variable {B : I → Matrix ι ι ℂ} {f : σ → (ι → ℂ) → E} {K : ℝ}

/-- Any two orthogonal eigenstates with a captured mass above one must be
distinguished by a probability difference or a transition for some field. -/
theorem MeasuredBy.visible (hm : MeasuredBy B f K) {H : Matrix ι ι ℂ}
    {p q : State H} {δ η ξ : ℝ} (hg : |p.energy - q.energy| ≤ δ)
    (ho : star p.vec ⬝ᵥ q.vec = 0) (hc : Captured f p.vec q.vec ξ)
    (hη : 0 < η) (hk : Fintype.card σ * (3 * (K * η)) < 2 * ξ) :
    ∃ i, Visible H (B i) δ η := by
  obtain ⟨z, hz, hmass⟩ := hc
  by_contra! h
  have htest (i) :
      ‖elem p.vec (B i) p.vec - elem q.vec (B i) q.vec‖ ≤ η ∧
      ‖elem p.vec (B i) q.vec‖ ≤ η := by
    constructor
    · exact (lt_of_not_ge fun hge => h i ⟨p, q, hg, ho, Or.inl hge⟩).le
    · exact (lt_of_not_ge fun hge => h i ⟨p, q, hg, ho, Or.inr hge⟩).le
  have hlocal (b : σ) :
      2 * (‖⟪f b p.vec, z b⟫_ℂ‖ ^ 2 + ‖⟪f b q.vec, z b⟫_ℂ‖ ^ 2) ≤
      ‖f b p.vec‖ ^ 2 + ‖f b q.vec‖ ^ 2 + 3 * (K * η) := by
    obtain ⟨r, c, hK, he⟩ := hm.2 b
    apply mass_bound _ _ _ (hz b)
    · rw [he, he, p.unit, q.unit, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      simp_rw [← mul_sub]
      exact weighted_bound _ _ hK hη.le (fun i => (htest i).1)
    · rw [he, ho, mul_zero, zero_add]
      exact weighted_bound _ _ hK hη.le (fun i => (htest i).2)
  have hsum := sum_le_sum (s := univ) fun b _ => hlocal b
  rw [sum_add_distrib] at hmass
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, hm.1 p.vec p.unit,
    hm.1 q.vec q.unit, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

/-- A sufficient condition allowing errors of fixed size, independently
of the number of outcomes. The vectors z may vary with b. -/
lemma MeasuredBy.captured_of_approximation (hm : MeasuredBy B f K)
    {x y : ι → ℂ} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    {z : σ → E} (hz : ∀ b, ‖z b‖ = 1) (u v : σ → ℂ) {ξ : ℝ}
    (herr : (∑ b, (‖f b x - u b • z b‖ ^ 2 + ‖f b y - v b • z b‖ ^ 2)) ≤ 1 - ξ) :
    Captured f x y ξ := by
  refine ⟨z, hz, ?_⟩
  have hl := sum_le_sum (s := univ) fun b _ =>
    add_le_add (mass_deficit_le (f b x) _ (hz b) (u b))
      (mass_deficit_le (f b y) _ (hz b) (v b))
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hm.1 x hx, hm.1 y hy] at hl
  rw [sum_add_distrib]
  linarith

end Mbl.Probability
