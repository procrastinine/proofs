import Kpz.Profile.WaveFluctuation

/-!
# Testing the fluctuations with a weight

The logarithmic potential benefits from the squared change of Casimir
divided by the sum of the two shifted eigenvalues. A weighted
Cauchy–Schwarz inequality controls this expression without requiring any
restriction on the allowed changes of eigenvalue.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c c₀ W : ℝ}
variable {Y : Matrix α α ℂ}

omit [DecidableEq α] in
lemma pair_neg (X Y : Matrix α α ℂ) : pair X (-Y) = -pair X Y := by
  simp only [pair,Matrix.mul_neg,trace_neg,Complex.neg_re]

lemma pair_squared (X Y : Matrix α α ℂ) : pair X Y ^ 2 ≤ hn X ^ 2 * hn Y ^ 2 := by
  rw [← mul_pow,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_,pair_le X Y⟩) _
  have h := pair_le X (-Y)
  rw [pair_neg,hn_neg] at h
  linarith only [h]

/-- The test observable has one controlled Casimir derivative, even
though its Hilbert norm may grow with the width. -/
theorem test_energy [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y) (hc₀ : 0 ≤ c) (hsmall : 8*d*c ≤ W) :
    let B := Zof A 2 c₀ * (Y ⊗ₖ 1)
    (2+c)*hn B^2 + pair B (liftLin A.casL B) ≤ 4*d^2*W*(1+c) := by
  intro B
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by have := S.two_le; omega)
  have hB : hn B^2 = W*d := by rw [interaction_norm hz,embedded_norm,hy,one_pow,mul_one]
  have h₁ : pair B (secondBracket A c₀ Y) = 0 := orthogonal_test hz Y
  have h₂ : pair B (Y ⊗ₖ 1) = d*c₀ := by
    unfold B
    rw [pair_symm,weighted_pair,trR_mul_kron,trR_Zof,Matrix.smul_mul,Matrix.one_mul,
      pair_smul,pair_self,hy,one_pow,mul_one,Fintype.card_fin]
  have h₃ := remainder_pair_le hS c₀ hy hc (-B)
  rw [pair_neg,pair_symm _ B,hn_neg,hB] at h₃
  have he : liftLin A.casL B = (c:ℂ) • B + (S.𝔤.Cadj:ℂ) • (B - (c₀:ℂ) • (Y ⊗ₖ 1)) +
      (secondBracket A c₀ Y - remainder A c₀ Y) := interaction_test A c₀ hc
  rw [he,pair_add,pair_add,pair_smul,pair_smul,pair_sub,pair_sub,pair_smul,
    pair_self,hB,h₁,h₂,hS.Cadj (dimension_pos hS)]
  have hq : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have hp : 1 ≤ (d:ℝ)^2 := hd.trans hq
  nlinarith only [h₃,mul_le_mul_of_nonneg_right hsmall hc₀,sq_nonneg ((d:ℝ)*c₀),
    mul_le_mul_of_nonneg_right hq hw.le,mul_le_mul_of_nonneg_right hq (mul_nonneg hw.le hc₀),
    mul_le_mul_of_nonneg_right hp (mul_nonneg hw.le hc₀),
    mul_nonneg (sq_nonneg (d:ℝ)) hw.le]

/-- A weighted second moment of the Casimir change. The weight allows
unrestricted changes of eigenvalue. -/
def weightedVariance {ι : Type*} [Fintype ι] (p v : ι → ℝ) (c : ℝ) :=
  ∑ i, p i * (v i-c)^2 / (2+c+v i)

lemma weightedVariance_nonneg {ι : Type*} [Fintype ι] {p v : ι → ℝ} (hc : 0 ≤ c)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ weightedVariance p v c :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hp i) (sq_nonneg _))
    (by have := hv i; positivity)

/-- Lower control from a matrix element of the residual and an upper
bound for the energy of the test observable. -/
lemma tested_variance {ι : Type*} [Fintype ι] {p v q r : ι → ℝ}
    (hd : 0 < (d:ℝ)) (hc : 0 ≤ c)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, 0 ≤ q i)
    (hcs : ∀ i, r i ^ 2 ≤ q i * (d*p i))
    (hlo : 2*c ≤ -∑ i, (v i-c)*r i)
    (hhi : (2+c)*(∑ i, q i) + (∑ i, v i*q i) ≤ 4*d^2*W*(1+c)) :
    c^2 ≤ d^3*W*(1+c)*weightedVariance p v c := by
  have ht := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => (v i-c)*r i) (f := fun i => (2+c+v i)*q i)
    (g := fun i => (d:ℝ)*(p i*(v i-c)^2/(2+c+v i))) Finset.univ
    (fun i _ => by have := hv i; have := hq i; positivity)
    (fun i _ => by have := hv i; have := hp i; positivity) (by
      intro i _
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (hcs i) (sq_nonneg _)).trans_eq ?_
      have := hv i
      field_simp)
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have ht' : (∑ i, (v i-c)*r i)^2 ≤
      ((2+c)*(∑ i, q i) + (∑ i, v i*q i)) * (d*weightedVariance p v c) := by
    unfold weightedVariance
    simp only [add_mul]
    exact ht
  have h₁ := ht'.trans (mul_le_mul_of_nonneg_right hhi
    (mul_nonneg hd.le (weightedVariance_nonneg hc hp hv)))
  have h₂ := pow_le_pow_left₀ (by positivity) hlo 2
  rw [neg_sq] at h₂
  linarith only [h₁,h₂]

end Kpz.Profile.Casimir
