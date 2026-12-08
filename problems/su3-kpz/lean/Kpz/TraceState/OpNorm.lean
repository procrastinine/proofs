import Kpz.TraceState.Chf

/-! # The operator norm on the chain and second-order expansion of `e^{X} e^{Z}`

`opN A = ‖A‖` for the operator norm of `A` acting on `ℓ²(Config d L)` (the norm of the C*-algebra
of the chain), defined through `Matrix.toEuclideanCLM`. It is submultiplicative, bounds the trace
state (`norm_tau_le_opN`) and the norm `‖·‖₂` (`n2_le_opN`), and `‖e^{iX}‖ = 1` is not needed:
the expansion `e^{X} e^{Z} = 1 + X + Z + X²/2 + Z²/2 + XZ + O((‖X‖ + ‖Z‖)³)`
(`norm_exp_mul_exp_sub_le`) is proved in any complete normed algebra and transferred. -/

noncomputable section
open Matrix

namespace Kpz.TraceState

open Kpz.Singlet (Op Config expI evo hs hs_nonneg)

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

theorem inv_factorial_add_three_le (n : ℕ) : ((n + 3).factorial : ℝ)⁻¹ ≤ (1 / 2) ^ (n + 1) := by
  have h : 2 ^ (n + 1) ≤ (n + 3).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ]
      calc 2 ^ (n + 1) * 2 ≤ (n + 3).factorial * (n + 1 + 3) := Nat.mul_le_mul ih (by omega)
        _ = (n + 1 + 3) * (n + 3).factorial := by ring
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

/-- `‖e^x - 1 - x - x²/2‖ ≤ ‖x‖³` for `‖x‖ ≤ 1`. -/
theorem norm_exp_sub_quad_le (x : 𝔸) (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - (1 + x + (1 / 2 : ℂ) • x ^ 2)‖ ≤ ‖x‖ ^ 3 := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have h3 := (hasSum_nat_add_iff' 3).2 hs
  have e : ∑ i ∈ Finset.range 3, ((i.factorial : ℂ)⁻¹) • x ^ i = 1 + x + (1 / 2 : ℂ) • x ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [e] at h3
  refine h3.norm_le_of_bounded (g := fun n => ‖x‖ ^ 3 * (1 / 2) ^ (n + 1)) ?_ ?_
  · have := hasSum_geometric_two.mul_left (‖x‖ ^ 3 / 2)
    convert this using 1
    · funext n; rw [pow_succ]; ring
    · ring
  · intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : ‖x ^ (n + 3)‖ ≤ ‖x‖ ^ (n + 3) := norm_pow_le x (n + 3)
    have h2 : ‖x‖ ^ (n + 3) ≤ ‖x‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)
    have h4 := inv_factorial_add_three_le n
    calc ((n + 3).factorial : ℝ)⁻¹ * ‖x ^ (n + 3)‖ ≤ (1 / 2) ^ (n + 1) * ‖x‖ ^ 3 :=
          mul_le_mul h4 (h1.trans h2) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem norm_one_add_add_le (x : 𝔸) (hx : ‖x‖ ≤ 1) : ‖1 + x + (1 / 2 : ℂ) • x ^ 2‖ ≤ 5 / 2 := by
  have h1 : ‖(1 / 2 : ℂ) • x ^ 2‖ ≤ 1 / 2 := by
    rw [norm_smul]
    have : ‖x ^ 2‖ ≤ 1 := (norm_pow_le x 2).trans (pow_le_one₀ (norm_nonneg _) hx)
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e]; linarith
  calc ‖1 + x + (1 / 2 : ℂ) • x ^ 2‖ ≤ ‖(1 : 𝔸)‖ + ‖x‖ + ‖(1 / 2 : ℂ) • x ^ 2‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 + 1 / 2 := by rw [norm_one]; linarith
    _ = 5 / 2 := by norm_num

/-- `‖e^x e^z - (1 + x + z + x²/2 + z²/2 + xz)‖ ≤ 8 (‖x‖ + ‖z‖)³` for `‖x‖ + ‖z‖ ≤ 1`. -/
theorem norm_exp_mul_exp_sub_le (x z : 𝔸) (h : ‖x‖ + ‖z‖ ≤ 1) :
    ‖NormedSpace.exp x * NormedSpace.exp z -
        (1 + x + z + (1 / 2 : ℂ) • x ^ 2 + (1 / 2 : ℂ) • z ^ 2 + x * z)‖ ≤
      8 * (‖x‖ + ‖z‖) ^ 3 := by
  have hx : ‖x‖ ≤ 1 := by linarith [norm_nonneg z]
  have hz : ‖z‖ ≤ 1 := by linarith [norm_nonneg x]
  set Px := 1 + x + (1 / 2 : ℂ) • x ^ 2
  set Pz := 1 + z + (1 / 2 : ℂ) • z ^ 2
  set rx := NormedSpace.exp x - Px
  set rz := NormedSpace.exp z - Pz
  have erx : NormedSpace.exp x = Px + rx := by simp [rx]
  have erz : NormedSpace.exp z = Pz + rz := by simp [rz]
  have key : NormedSpace.exp x * NormedSpace.exp z -
      (1 + x + z + (1 / 2 : ℂ) • x ^ 2 + (1 / 2 : ℂ) • z ^ 2 + x * z) =
      ((1 / 2 : ℂ) • (x * z ^ 2) + (1 / 2 : ℂ) • (x ^ 2 * z) + (1 / 4 : ℂ) • (x ^ 2 * z ^ 2)) +
        Px * rz + rx * NormedSpace.exp z := by
    rw [erx, erz]
    simp only [Px, Pz, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, sq, mul_assoc]
    module
  rw [key]
  have hrx := norm_exp_sub_quad_le x hx
  have hrz := norm_exp_sub_quad_le z hz
  have hPx := norm_one_add_add_le x hx
  have hPz := norm_one_add_add_le z hz
  have hez : ‖NormedSpace.exp z‖ ≤ 4 := by
    rw [erz]
    calc ‖Pz + rz‖ ≤ ‖Pz‖ + ‖rz‖ := norm_add_le _ _
      _ ≤ 5 / 2 + 1 := by
          have : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
          linarith
      _ ≤ 4 := by norm_num
  set a := ‖x‖
  set b := ‖z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have t1 : ‖(1 / 2 : ℂ) • (x * z ^ 2)‖ ≤ 1 / 2 * (a * b ^ 2) := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le _ _)
  have t2 : ‖(1 / 2 : ℂ) • (x ^ 2 * z)‖ ≤ 1 / 2 * (a ^ 2 * b) := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le _ _)
  have t3 : ‖(1 / 4 : ℂ) • (x ^ 2 * z ^ 2)‖ ≤ 1 / 4 * (a ^ 2 * b ^ 2) := by
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr <;> exact norm_pow_le _ _)
  have t4 : ‖Px * rz‖ ≤ 5 / 2 * b ^ 3 :=
    (norm_mul_le _ _).trans (mul_le_mul hPx hrz (norm_nonneg _) (by norm_num))
  have t5 : ‖rx * NormedSpace.exp z‖ ≤ a ^ 3 * 4 :=
    (norm_mul_le _ _).trans (mul_le_mul hrx hez (norm_nonneg _) (by positivity))
  have hab : a + b ≤ 1 := h
  calc _ ≤ ‖(1 / 2 : ℂ) • (x * z ^ 2) + (1 / 2 : ℂ) • (x ^ 2 * z) + (1 / 4 : ℂ) • (x ^ 2 * z ^ 2)‖ +
        ‖Px * rz‖ + ‖rx * NormedSpace.exp z‖ := norm_add₃_le
    _ ≤ (1 / 2 * (a * b ^ 2) + 1 / 2 * (a ^ 2 * b) + 1 / 4 * (a ^ 2 * b ^ 2)) +
        5 / 2 * b ^ 3 + a ^ 3 * 4 := by
        gcongr
        exact norm_add₃_le.trans (by gcongr)
    _ ≤ 8 * (a + b) ^ 3 := by
        have hab2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * b := by
          have : b ^ 2 ≤ b := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb,
          pow_nonneg ha 3, pow_nonneg hb 3]

end General

variable {d L : ℕ}

/-- The operator norm of a matrix on the chain. -/
def opN (A : Op d L) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A‖

theorem opN_nonneg (A : Op d L) : 0 ≤ opN A := norm_nonneg _

theorem opN_mul_le (A B : Op d L) : opN (A * B) ≤ opN A * opN B := by
  unfold opN; rw [map_mul]; exact norm_mul_le _ _

theorem opN_add_le (A B : Op d L) : opN (A + B) ≤ opN A + opN B := by
  unfold opN; rw [map_add]; exact norm_add_le _ _

theorem opN_sub_le (A B : Op d L) : opN (A - B) ≤ opN A + opN B := by
  unfold opN; rw [map_sub]; exact norm_sub_le _ _

theorem opN_smul (c : ℂ) (A : Op d L) : opN (c • A) = ‖c‖ * opN A := by
  unfold opN; rw [map_smul]; exact norm_smul _ _

theorem opN_sum_le {ι : Type*} (s : Finset ι) (A : ι → Op d L) :
    opN (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opN (A i) := by
  unfold opN; rw [map_sum]; exact norm_sum_le _ _

theorem continuous_toEuclideanCLM :
    Continuous (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L)) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L)).toAlgEquiv.toLinearMap

open scoped Matrix.Norms.Frobenius in
theorem toEuclideanCLM_exp (A : Op d L) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A) :=
  NormedSpace.map_exp _ continuous_toEuclideanCLM A

/-- A diagonal matrix element is bounded by the operator norm. -/
theorem norm_apply_self_le_opN (A : Op d L) (w : Config d L) : ‖A w w‖ ≤ opN A := by
  unfold opN
  set e : EuclideanSpace ℂ (Config d L) := EuclideanSpace.single w 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e) w = A w w := by
    simp [e, EuclideanSpace.single, Matrix.mulVec, dotProduct, Pi.single_apply]
  calc ‖A w w‖ = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e) w‖ := by rw [h1]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [he, mul_one]

/-- `|τ(A)| ≤ ‖A‖`. -/
theorem norm_tau_le_opN (A : Op d L) : ‖tau A‖ ≤ opN A := by
  unfold tau
  rw [norm_div, norm_pow, Complex.norm_natCast, Matrix.trace]
  have hsum : ‖∑ w, A.diag w‖ ≤ (d : ℝ) ^ L * opN A := by
    calc ‖∑ w, A.diag w‖ ≤ ∑ w : Config d L, ‖A w w‖ := norm_sum_le _ _
      _ ≤ ∑ _w : Config d L, opN A := Finset.sum_le_sum fun w _ => norm_apply_self_le_opN A w
      _ = (d : ℝ) ^ L * opN A := by simp [Finset.card_univ, Fintype.card_fin]
  rcases eq_or_lt_of_le (pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) L) with h | h
  · rw [← h, div_zero]; exact opN_nonneg A
  · rw [div_le_iff₀ h]; linarith

/-- `‖A‖₂ ≤ ‖A‖`. -/
theorem n2_le_opN (A : Op d L) : n2 A ≤ opN A := by
  have hcol : ∀ w : Config d L, ∑ w', ‖A w' w‖ ^ 2 ≤ opN A ^ 2 := by
    intro w
    set e : EuclideanSpace ℂ (Config d L) := EuclideanSpace.single w 1
    have he : ‖e‖ = 1 := by simp [e]
    have h1 : ∀ w', (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e) w' = A w' w := by
      intro w'; simp [e, EuclideanSpace.single, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e‖ ≤ opN A := by
      have := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A) e
      rw [he, mul_one] at this; exact this
    have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d L) A e‖ ^ 2 = ∑ w', ‖A w' w‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp only [h1]
    rw [← h3]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hs' : hs A ≤ (d : ℝ) ^ L * opN A ^ 2 := by
    rw [Kpz.Singlet.hs_eq_sum, Finset.sum_comm]
    calc ∑ y : Config d L, ∑ x : Config d L, ‖A x y‖ ^ 2 ≤ ∑ _y : Config d L, opN A ^ 2 :=
          Finset.sum_le_sum fun w _ => hcol w
      _ = _ := by simp [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  unfold n2
  have hq : hs A / (d : ℝ) ^ L ≤ opN A ^ 2 := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (d : ℝ) ^ L by positivity) with h | h
    · rw [← h, div_zero]; positivity
    · rw [div_le_iff₀ h]; linarith
  calc √(hs A / (d : ℝ) ^ L) ≤ √(opN A ^ 2) := Real.sqrt_le_sqrt hq
    _ = opN A := Real.sqrt_sq (opN_nonneg A)

end Kpz.TraceState
