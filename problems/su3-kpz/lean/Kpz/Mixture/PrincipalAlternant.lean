import Kpz.Mixture.Label
import Kpz.Mixture.PrincipalSpin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The principal specialization of the alternants

For `q = diag(q_1, …, q_d)`, `q_i = (d+1)/2 - i`, and `z_i = ζ e^{-iθ q_i}`, the alternant
`det(z_i^{ℓ_j})`, `ℓ_j = λ_j + d - j`, is a Vandermonde determinant (proof of thm:mixture):

`det(z_i^{ℓ_j}) = ζ^{Σ_j ℓ_j} Π_{i<j} (-2i) sin(θ (λ_i - λ_j + j - i)/2)`   (`alternant_prinPoint`).

Consequently (`sinProd_eq`) the product of sines is
`d_λ · Π_{i<j} (θ (j-i)/2) · Π_{i<j} sinc(θ (λ_i - λ_j + j - i)/2)`, which turns the character
expansion into eq:mixture.
-/
noncomputable section
open Matrix Finset
namespace Kpz.Mixture

variable {d : ℕ}

/-- The half-width `(λ_i - λ_j + j - i)/2` of the uniform variable attached to the pair `i < j`
(eq:mixture). -/
def halfWidth (lam : Fin d → ℕ) (i j : Fin d) : ℝ := ((lam i : ℝ) - lam j + ((j : ℝ) - i)) / 2

/-- `Π_{i<j} sin(θ (λ_i - λ_j + j - i)/2)`. -/
def sinProd (lam : Fin d → ℕ) (θ : ℝ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Ioi i, Real.sin (θ * halfWidth lam i j)

/-- `Π_{i<j} sinc(θ (λ_i - λ_j + j - i)/2)`, the characteristic function of
`Σ_{i<j} U_{(λ_i - λ_j + j - i)/2}` (eq:mixture). -/
def sincProd (lam : Fin d → ℕ) (θ : ℝ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Ioi i, Real.sinc (θ * halfWidth lam i j)

/-- `Π_{i<j} θ (j - i)/2`. -/
def scaleProd (d : ℕ) (θ : ℝ) : ℝ := ∏ i : Fin d, ∏ j ∈ Ioi i, θ * (((j : ℝ) - i) / 2)

/-- `Π_{i<j} (-2i)`. -/
def pairConst (d : ℕ) : ℂ := ∏ i : Fin d, ∏ _j ∈ Ioi i, -(2 * Complex.I)

/-- `z_i = ζ e^{-iθ q_i}`: the diagonal entries of `ζ e^{-iθq}`. -/
def prinPoint (d : ℕ) (ζ : ℂ) (θ : ℝ) (i : Fin d) : ℂ :=
  ζ * Complex.exp (-((θ * prinSpin d i : ℝ) : ℂ) * Complex.I)

lemma pairConst_ne_zero (d : ℕ) : pairConst d ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    neg_ne_zero.2 (mul_ne_zero two_ne_zero Complex.I_ne_zero)

lemma shifted_cast (lam : Fin d → ℕ) (j : Fin d) :
    ((shifted lam j : ℕ) : ℝ) = (lam j : ℝ) + ((d : ℝ) - 1 - j) := by
  have h : (j : ℕ) ≤ d - 1 := by have := j.isLt; omega
  have h1 : 1 ≤ d := by have := j.isLt; omega
  rw [shifted, Nat.cast_add, Nat.cast_sub h, Nat.cast_sub h1, Nat.cast_one]

lemma sum_shifted (lam : Fin d → ℕ) :
    ∑ j, shifted lam j = ∑ j, lam j + ∑ j, shifted (0 : Fin d → ℕ) j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [shifted]

/-- Each index occurs in `d - 1` pairs (proof of thm:mixture). -/
lemma prod_pairs_mul {M : Type*} [CommMonoid M] (s : Fin d → M) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (s i * s j) = ∏ k : Fin d, s k ^ (d - 1) := by
  have h : ∏ i : Fin d, ∏ j ∈ Ioi i, s j = ∏ j : Fin d, ∏ i ∈ Iio j, s j :=
    Finset.prod_comm' (by simp)
  simp only [Finset.prod_mul_distrib]
  rw [h]
  simp only [Finset.prod_const, Fin.card_Ioi, Fin.card_Iio]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_add]
  congr 1
  have := k.isLt
  omega

lemma exp_sub_exp (x y : ℂ) :
    Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (x / 2 * Complex.I) * Complex.exp (y / 2 * Complex.I) *
        (2 * Complex.I * Complex.sin ((x - y) / 2)) := by
  have h1 : Complex.exp (x * Complex.I) = Complex.exp (x / 2 * Complex.I) *
      Complex.exp (y / 2 * Complex.I) * Complex.exp ((x - y) / 2 * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (y * Complex.I) = Complex.exp (x / 2 * Complex.I) *
      Complex.exp (y / 2 * Complex.I) * Complex.exp (-((x - y) / 2) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2, Complex.sin]
  linear_combination (Complex.exp (x / 2 * Complex.I) * Complex.exp (y / 2 * Complex.I) *
    (Complex.exp ((x - y) / 2 * Complex.I) - Complex.exp (-((x - y) / 2) * Complex.I))) *
      Complex.I_sq

/-- **Principal specialization** (proof of thm:mixture). -/
theorem alternant_prinPoint (lam : Fin d → ℕ) (ζ : ℂ) (θ : ℝ) :
    alternant lam (prinPoint d ζ θ) =
      ζ ^ (∑ j, shifted lam j) * (pairConst d * (sinProd lam θ : ℂ)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin d → ℂ,
      x = fun j => Complex.exp (((θ * (shifted lam j : ℝ) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin d → ℂ, c = fun j =>
      Complex.exp (-((θ * (shifted lam j : ℝ) * ((d : ℝ) - 1) / 2 : ℝ) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin d → ℂ,
      s = fun j => Complex.exp (((θ * (shifted lam j : ℝ) : ℝ) : ℂ) / 2 * Complex.I) := ⟨_, rfl⟩
  have hmat : (Matrix.of fun i j => prinPoint d ζ θ i ^ shifted lam j) =
      Matrix.of fun i j => (ζ ^ shifted lam j * c j) * (vandermonde x)ᵀ i j := by
    ext i j
    rw [of_apply, of_apply, prinPoint, mul_pow, ← Complex.exp_nat_mul, transpose_apply,
      vandermonde_apply, hx, hc]
    simp only
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [prinSpin]
    push_cast
    ring
  have hdiff : ∀ i j : Fin d, x j - x i =
      (s i * s j) * (-(2 * Complex.I) * ((Real.sin (θ * halfWidth lam i j) : ℝ) : ℂ)) := by
    intro i j
    rw [hx, hs]
    simp only
    rw [exp_sub_exp]
    have e : (((θ * (shifted lam j : ℝ) : ℝ) : ℂ) - ((θ * (shifted lam i : ℝ) : ℝ) : ℂ)) / 2 =
        -((θ * halfWidth lam i j : ℝ) : ℂ) := by
      rw [shifted_cast, shifted_cast, halfWidth]
      push_cast
      ring
    rw [e, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hcs : (∏ j, c j) * ∏ k, s k ^ (d - 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    have hd : 1 ≤ d := by have := k.isLt; omega
    rw [hc, hs]
    simp only
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hd]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hpairs : (∏ i : Fin d, ∏ _j ∈ Ioi i, s i) * ∏ i : Fin d, ∏ j ∈ Ioi i, s j =
      ∏ k : Fin d, s k ^ (d - 1) := by
    simpa only [Finset.prod_mul_distrib] using prod_pairs_mul s
  rw [alternant, hmat, det_mul_row, det_transpose, det_vandermonde]
  simp only [hdiff, Finset.prod_mul_distrib]
  rw [hpairs, Finset.prod_pow_eq_pow_sum, sinProd, pairConst]
  simp only [Complex.ofReal_prod]
  calc _ = ζ ^ (∑ j, shifted lam j) * ((∏ j, c j) * ∏ k, s k ^ (d - 1)) *
        ((∏ i : Fin d, ∏ _j ∈ Ioi i, -(2 * Complex.I)) *
          ∏ i : Fin d, ∏ j ∈ Ioi i, ((Real.sin (θ * halfWidth lam i j) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hcs, mul_one]

/-! ### From sines to `sinc` -/

lemma halfWidth_zero (i j : Fin d) : halfWidth (0 : Fin d → ℕ) i j = ((j : ℝ) - i) / 2 := by
  simp [halfWidth]

lemma sub_pos_of_mem_Ioi {i j : Fin d} (h : j ∈ Ioi i) : (0 : ℝ) < (j : ℝ) - i := by
  have h1 : i < j := Finset.mem_Ioi.1 h
  have h2 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

lemma weylDim_pos {lam : Fin d → ℕ} (h : Antitone lam) : 0 < weylDim lam := by
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have h1 := sub_pos_of_mem_Ioi hj
  have h2 : (lam j : ℝ) ≤ lam i := by exact_mod_cast h (Finset.mem_Ioi.1 hj).le
  exact div_pos (by linarith) h1

lemma weylDim_zero : weylDim (0 : Fin d → ℕ) = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  have h1 := sub_pos_of_mem_Ioi hj
  simp only [Pi.zero_apply, Nat.cast_zero, sub_zero, zero_add]
  exact div_self h1.ne'

/-- `Π sin(θ h_{ij}(λ)) = d_λ · Π θ (j-i)/2 · Π sinc(θ h_{ij}(λ))`. -/
lemma sinProd_eq (lam : Fin d → ℕ) (θ : ℝ) :
    sinProd lam θ = weylDim lam * (scaleProd d θ * sincProd lam θ) := by
  unfold sinProd weylDim scaleProd sincProd
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have h1 := sub_pos_of_mem_Ioi hj
  have h2 : ∀ y : ℝ, Real.sin y = y * Real.sinc y := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · rw [Real.sinc_of_ne_zero hy]
      field_simp
  rw [h2, halfWidth]
  field_simp

lemma scaleProd_ne_zero (d : ℕ) {θ : ℝ} (hθ : θ ≠ 0) : scaleProd d θ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ hj =>
    mul_ne_zero hθ (div_ne_zero (sub_pos_of_mem_Ioi hj).ne' two_ne_zero)

lemma sincProd_zero (lam : Fin d → ℕ) : sincProd lam 0 = 1 := by
  simp [sincProd, Real.sinc_zero]

lemma continuous_sincProd (lam : Fin d → ℕ) : Continuous (sincProd lam) :=
  continuous_finsetProd _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    Real.continuous_sinc.comp (continuous_id.mul continuous_const)

end Kpz.Mixture
