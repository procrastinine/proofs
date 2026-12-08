import Kpz.Noise.Classical
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The walk lifted to `ℤ` (thm:classical, the clause on the variance and the central
limit theorem of the lifted walk): proof of `Kpz.Noise.ClassicalWalkLift`.

* *Walk on `ℤ`.* For jump rates `a_y ≥ 0` supported in `|y| ≤ R`, the convolution powers
  `a^{*n}` are finitely supported; their moments of order `0, 1, 2` and their Fourier transforms
  follow by induction (`Kpz.Noise.jumpPow_moment0`, `Kpz.Noise.jumpPow_moment1`,
  `Kpz.Noise.jumpPow_moment2`, `Kpz.Noise.fourier_jumpPow`). The transition probabilities of
  the walk with rates `c_y` are `P_t = e^{-λt} Σ_n (tⁿ/n!) a^{*n}` with `a_y = c_y` for
  `y ≠ 0`, `a_0 = 0` and `λ = Σ_{y ≠ 0} c_y` (`Kpz.Noise.liftKernel`). Sums of `P_t` against
  functions of at most quadratic growth may be exchanged with the Poisson series by absolute
  convergence (`Kpz.Noise.hasSum_poisson_series`); this gives the forward equation, total mass
  one, the mean `t m`, the variance `t σ²` and the characteristic function
  `exp(t Σ_y c_y (e^{isy} - 1))`.
* *Central limit theorem.* The characteristic function of `(X_t - t m)/√t` converges to
  `e^{-σ²θ²/2}` by the third-order Taylor bound of the exponential
  (`Kpz.Noise.tendsto_charFun_lawAt`), and Lévy's continuity theorem
  (`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`) gives convergence in law along
  every sequence of times tending to infinity (`Kpz.Noise.liftKernel_clt`).
* *Lift.* A traceless one-site operator outside the window is orthogonal to every operator acting
  on the window (`Kpz.Noise.ntrace_siteOp_diagonal_mul`), so the rates on the ring vanish off the
  window; `2R < L` makes the window embed in the ring (`Kpz.Noise.ringAdd_injOn`), which turns
  the rates on the ring into rates on `ℤ`. The projection of `P_t` to the ring solves the forward
  equation of the walk on the ring with the same initial value as the correlation
  `τ(q_y e^{t𝓛} q_{x₀})/χ`, so the two agree by uniqueness of solutions of linear differential
  equations (`Kpz.Noise.classicalWalkLift`). -/

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace Kpz.Noise

noncomputable section

/-- The window `{-R, …, R}` of integer displacements. -/
abbrev window (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

/-- `g` vanishes outside `[-N, N]`. -/
def SuppIn (N : ℕ) (g : ℤ → ℝ) : Prop := ∀ z : ℤ, (N : ℤ) < |z| → g z = 0

/-- Convolution `(a * g)(z) = Σ_{|y| ≤ R} a(y) g(z - y)` on `ℤ`. -/
def jumpConv (R : ℕ) (a g : ℤ → ℝ) (z : ℤ) : ℝ := ∑ y ∈ window R, a y * g (z - y)

/-- The point mass at `0 ∈ ℤ`. -/
def pointMass (z : ℤ) : ℝ := if z = 0 then 1 else 0

/-- The convolution powers `a^{*n}` of `a`. -/
def jumpPow (R : ℕ) (a : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => pointMass
  | n + 1 => jumpConv R a (jumpPow R a n)

variable {R : ℕ} {a : ℤ → ℝ}

theorem jumpPow_zero : jumpPow R a 0 = pointMass := rfl

theorem jumpPow_succ (n : ℕ) : jumpPow R a (n + 1) = jumpConv R a (jumpPow R a n) := rfl

theorem jumpPow_nonneg (ha : ∀ y, 0 ≤ a y) (n : ℕ) (z : ℤ) : 0 ≤ jumpPow R a n z := by
  induction n generalizing z with
  | zero => simp only [jumpPow_zero, pointMass]; split_ifs <;> norm_num
  | succ n ih =>
    rw [jumpPow_succ, jumpConv]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (ih _)

theorem jumpPow_le (ha : ∀ y, 0 ≤ a y) (n : ℕ) (z : ℤ) :
    jumpPow R a n z ≤ (∑ y ∈ window R, a y) ^ n := by
  induction n generalizing z with
  | zero => simp only [jumpPow_zero, pointMass, pow_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [jumpPow_succ, jumpConv, pow_succ', Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (ha y)

theorem jumpPow_supp (n : ℕ) : SuppIn (R * n) (jumpPow R a n) := by
  induction n with
  | zero =>
    intro z hz
    simp only [Nat.mul_zero, Nat.cast_zero] at hz
    simp only [jumpPow_zero, pointMass, ite_eq_right_iff]
    rintro rfl
    rw [abs_zero] at hz
    exact absurd hz (lt_irrefl _)
  | succ n ih =>
    intro z hz
    rw [jumpPow_succ, jumpConv]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    rw [ih (z - y), mul_zero]
    push_cast at hz ⊢
    rcases lt_abs.1 hz with h | h
    · exact lt_abs.2 (Or.inl (by linarith))
    · exact lt_abs.2 (Or.inr (by linarith))

theorem summable_of_suppIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {g : ℤ → ℝ} (hg : SuppIn N g) (F : ℤ → E) : Summable fun z => g z • F z := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun z hz => ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
  rw [hg z, zero_smul]
  rcases hz with h | h
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl h)

theorem tsum_jumpConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {g : ℤ → ℝ} (hg : SuppIn N g) (F : ℤ → E) :
    ∑' z, jumpConv R a g z • F z = ∑ y ∈ window R, a y • ∑' u, g u • F (u + y) := by
  have h1 : ∀ z, jumpConv R a g z • F z = ∑ y ∈ window R, a y • (g (z - y) • F z) := by
    intro z
    rw [jumpConv, Finset.sum_smul]
    simp only [mul_smul]
  simp_rw [h1]
  have hs : ∀ y, Summable fun z => g (z - y) • F z := by
    intro y
    refine (Equiv.addRight y).summable_iff.1 ?_
    simpa [Function.comp_def] using summable_of_suppIn hg (fun u => F (u + y))
  rw [Summable.tsum_finsetSum fun y _ => (hs y).const_smul (a y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_const_smul'']
  congr 1
  rw [← (Equiv.addRight y).tsum_eq]
  simp

/-- The finite support of the convolution powers. -/
theorem jumpPow_eq_zero_of_lt {n : ℕ} {z : ℤ} (hz : ((R * n : ℕ) : ℤ) < |z|) :
    jumpPow R a n z = 0 :=
  jumpPow_supp n z hz

theorem summable_jumpPow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (F : ℤ → E) : Summable fun z => jumpPow R a n z • F z :=
  summable_of_suppIn (jumpPow_supp (R := R) (a := a) n) F

theorem summable_jumpPow (n : ℕ) : Summable fun z => jumpPow R a n z := by
  simpa using summable_jumpPow_smul (R := R) (a := a) n (fun _ : ℤ => (1 : ℝ))

theorem tsum_jumpPow_zero_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℤ → E) :
    ∑' z, jumpPow R a 0 z • F z = F 0 := by
  rw [tsum_eq_single 0 fun z hz => by simp [jumpPow_zero, pointMass, hz]]
  simp [jumpPow_zero, pointMass]

/-! ### Moments and Fourier transform of the convolution powers -/

theorem jumpPow_moment0 (n : ℕ) : ∑' z, jumpPow R a n z = (∑ y ∈ window R, a y) ^ n := by
  induction n with
  | zero => simpa using tsum_jumpPow_zero_smul (R := R) (a := a) (fun _ => (1 : ℝ))
  | succ n ih =>
    have h := tsum_jumpConv (R := R) (a := a) (jumpPow_supp (R := R) (a := a) n) (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [jumpPow_succ, h, ih, ← Finset.sum_mul, pow_succ, mul_comm]

theorem jumpPow_moment1_succ (n : ℕ) : ∑' z, jumpPow R a (n + 1) z * (z : ℝ) =
    (∑ y ∈ window R, a y) * ∑' z, jumpPow R a n z * (z : ℝ) +
      (∑ y ∈ window R, a y * y) * ∑' z, jumpPow R a n z := by
  have h := tsum_jumpConv (R := R) (a := a) (jumpPow_supp (R := R) (a := a) n) (fun z => (z : ℝ))
  simp only [smul_eq_mul, Int.cast_add] at h
  rw [jumpPow_succ, h]
  have h1 : Summable fun u => jumpPow R a n u * (u : ℝ) := by
    simpa only [smul_eq_mul] using summable_jumpPow_smul (R := R) (a := a) n (fun u => (u : ℝ))
  have h2 : ∀ y : ℤ, ∑' u, jumpPow R a n u * ((u : ℝ) + y) =
      ∑' u, jumpPow R a n u * u + y * ∑' u, jumpPow R a n u := by
    intro y
    simp only [mul_add]
    rw [Summable.tsum_add h1 ((summable_jumpPow (R := R) (a := a) n).mul_right _), tsum_mul_right,
      mul_comm]
  simp only [h2]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem jumpPow_moment2_succ (n : ℕ) : ∑' z, jumpPow R a (n + 1) z * (z : ℝ) ^ 2 =
    (∑ y ∈ window R, a y) * ∑' z, jumpPow R a n z * (z : ℝ) ^ 2 +
      2 * (∑ y ∈ window R, a y * y) * ∑' z, jumpPow R a n z * (z : ℝ) +
      (∑ y ∈ window R, a y * (y : ℝ) ^ 2) * ∑' z, jumpPow R a n z := by
  have h := tsum_jumpConv (R := R) (a := a) (jumpPow_supp (R := R) (a := a) n)
    (fun z => (z : ℝ) ^ 2)
  simp only [smul_eq_mul, Int.cast_add] at h
  rw [jumpPow_succ, h]
  have h1 : Summable fun u => jumpPow R a n u * (u : ℝ) := by
    simpa only [smul_eq_mul] using summable_jumpPow_smul (R := R) (a := a) n (fun u => (u : ℝ))
  have h1' : Summable fun u => jumpPow R a n u * (u : ℝ) ^ 2 := by
    simpa only [smul_eq_mul] using summable_jumpPow_smul (R := R) (a := a) n (fun u => (u : ℝ) ^ 2)
  have h2 : ∀ y : ℤ, ∑' u, jumpPow R a n u * ((u : ℝ) + y) ^ 2 =
      ∑' u, jumpPow R a n u * (u : ℝ) ^ 2 + 2 * y * ∑' u, jumpPow R a n u * u +
        (y : ℝ) ^ 2 * ∑' u, jumpPow R a n u := by
    intro y
    have e : ∀ u : ℤ, jumpPow R a n u * ((u : ℝ) + y) ^ 2 =
        jumpPow R a n u * (u : ℝ) ^ 2 + 2 * y * (jumpPow R a n u * u) +
          jumpPow R a n u * (y : ℝ) ^ 2 := by
      intro u; ring
    simp only [e]
    rw [Summable.tsum_add (h1'.add (h1.mul_left _))
        ((summable_jumpPow (R := R) (a := a) n).mul_right _),
      Summable.tsum_add h1' (h1.mul_left _), tsum_mul_left, tsum_mul_right]
    ring
  simp only [h2]
  rw [Finset.mul_sum (window R) (fun y => a y * (y : ℝ)) 2, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem jumpPow_moment1 (n : ℕ) : ∑' z, jumpPow R a (n + 1) z * (z : ℝ) =
    (n + 1) * (∑ y ∈ window R, a y) ^ n * ∑ y ∈ window R, a y * y := by
  induction n with
  | zero =>
    rw [jumpPow_moment1_succ]
    have h0 : ∑' z, jumpPow R a 0 z * (z : ℝ) = 0 := by
      simpa using tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ))
    rw [h0, jumpPow_moment0]
    ring
  | succ n ih =>
    rw [jumpPow_moment1_succ, ih, jumpPow_moment0]
    push_cast
    ring

theorem jumpPow_moment2 (n : ℕ) : ∑' z, jumpPow R a (n + 2) z * (z : ℝ) ^ 2 =
    (n + 2) * (∑ y ∈ window R, a y) ^ (n + 1) * (∑ y ∈ window R, a y * (y : ℝ) ^ 2) +
      (n + 2) * (n + 1) * (∑ y ∈ window R, a y) ^ n * (∑ y ∈ window R, a y * y) ^ 2 := by
  have h0 : ∑' z, jumpPow R a 0 z * (z : ℝ) ^ 2 = 0 := by
    have h := tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ) ^ 2)
    simp only [smul_eq_mul, Int.cast_zero] at h
    rw [h]
    norm_num
  have h00 : ∑' z, jumpPow R a 0 z * (z : ℝ) = 0 := by
    simpa using tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ))
  induction n with
  | zero =>
    rw [jumpPow_moment2_succ, jumpPow_moment2_succ, h0, h00, jumpPow_moment1, jumpPow_moment0,
      jumpPow_moment0]
    ring
  | succ n ih =>
    rw [jumpPow_moment2_succ, ih, jumpPow_moment1, jumpPow_moment0]
    push_cast
    ring

theorem jumpPow_moment2_one :
    ∑' z, jumpPow R a 1 z * (z : ℝ) ^ 2 = ∑ y ∈ window R, a y * (y : ℝ) ^ 2 := by
  have h0 : ∑' z, jumpPow R a 0 z * (z : ℝ) ^ 2 = 0 := by
    have h := tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ) ^ 2)
    simp only [smul_eq_mul, Int.cast_zero] at h
    rw [h]
    norm_num
  have h00 : ∑' z, jumpPow R a 0 z * (z : ℝ) = 0 := by
    simpa using tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ))
  rw [jumpPow_moment2_succ, h0, h00, jumpPow_moment0]
  ring

theorem fourier_jumpPow (s : ℝ) (n : ℕ) :
    ∑' z, jumpPow R a n z • Complex.exp (Complex.I * s * z) =
      (∑ y ∈ window R, (a y : ℂ) * Complex.exp (Complex.I * s * y)) ^ n := by
  induction n with
  | zero => rw [tsum_jumpPow_zero_smul]; simp
  | succ n ih =>
    rw [jumpPow_succ, tsum_jumpConv (jumpPow_supp (R := R) (a := a) n)]
    have h : ∀ y : ℤ, ∑' u, jumpPow R a n u • Complex.exp (Complex.I * s * ((u + y : ℤ) : ℂ)) =
        (∑' u, jumpPow R a n u • Complex.exp (Complex.I * s * u)) *
          Complex.exp (Complex.I * s * y) := by
      intro y
      rw [← tsum_mul_right]
      congr 1
      funext u
      push_cast
      rw [mul_add, Complex.exp_add, smul_mul_assoc]
    simp only [h, ih]
    rw [pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.real_smul]
    ring

/-! ### Exponential series -/

theorem hasSum_exp_real (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem hasSum_exp_complex (x : ℂ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem pow_div_factorial_succ (t : ℝ) (n : ℕ) :
    t ^ (n + 1) / ((n + 1).factorial : ℝ) * (n + 1) = t * (t ^ n / n.factorial) := by
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
  ring

/-! ### Exchanging the Poisson series and the sum over `ℤ` -/

theorem sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 ^ n := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem summable_series_jumpPow (ha : ∀ y, 0 ≤ a y) (t : ℝ) (z : ℤ) :
    Summable fun n : ℕ => t ^ n / n.factorial * jumpPow R a n z := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|t| * ∑ y ∈ window R, a y))
    fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
    abs_of_nonneg (jumpPow_nonneg ha n z), mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (jumpPow_le ha n z) (by positivity)

/-- **Exchange of the two sums**: for `F` of at most quadratic growth,
`Σ_z (Σ_n tⁿ/n! a^{*n}(z)) F(z) = Σ_n tⁿ/n! Σ_z a^{*n}(z) F(z)`. -/
theorem hasSum_poisson_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ha : ∀ y, 0 ≤ a y) (t : ℝ) (F : ℤ → E) (C : ℝ)
    (hF : ∀ z, ‖F z‖ ≤ C * (1 + (z : ℝ) ^ 2)) :
    HasSum (fun z => (∑' n : ℕ, t ^ n / n.factorial * jumpPow R a n z) • F z)
      (∑' n : ℕ, (t ^ n / n.factorial) • ∑' z, jumpPow R a n z • F z) := by
  set A := ∑ y ∈ window R, a y with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun y _ => ha y
  have hC : 0 ≤ C := by
    have := hF 0
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at this
    exact (norm_nonneg _).trans this
  set G : ℕ × ℤ → E := fun p => (t ^ p.1 / p.1.factorial * jumpPow R a p.1 p.2) • F p.2 with hG
  set B : ℕ × ℤ → ℝ := fun p =>
    jumpPow R a p.1 p.2 * (|t| ^ p.1 / p.1.factorial * (C * (1 + ((R : ℝ) * p.1) ^ 2))) with hB
  have hB0 : 0 ≤ B := fun p => mul_nonneg (jumpPow_nonneg ha _ _) (by positivity)
  have hGB : ∀ p, ‖G p‖ ≤ B p := by
    rintro ⟨n, z⟩
    simp only [hG, hB, norm_smul, Real.norm_eq_abs]
    by_cases hz : jumpPow R a n z = 0
    · simp [hz]
    have hzR : |(z : ℝ)| ≤ R * n := by
      by_contra h
      push Not at h
      refine hz (jumpPow_supp n z ?_)
      have : ((R * n : ℕ) : ℝ) < |(z : ℝ)| := by push_cast; exact h
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    have hz2 : (z : ℝ) ^ 2 ≤ ((R : ℝ) * n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hzR 2
    have hFz : ‖F z‖ ≤ C * (1 + ((R : ℝ) * n) ^ 2) :=
      (hF z).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (jumpPow_nonneg ha n z)]
    calc |t| ^ n / n.factorial * jumpPow R a n z * ‖F z‖ ≤
        |t| ^ n / n.factorial * jumpPow R a n z * (C * (1 + ((R : ℝ) * n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hFz (mul_nonneg (by positivity) (jumpPow_nonneg ha n z))
      _ = _ := by ring
  have hBs : Summable B := by
    refine (summable_prod_of_nonneg hB0).2 ⟨fun n => ?_, ?_⟩
    · simpa only [hB] using (summable_jumpPow (R := R) (a := a) n).mul_right
        (|t| ^ n / n.factorial * (C * (1 + ((R : ℝ) * n) ^ 2)))
    have hrow : ∀ n : ℕ, ∑' z, B (n, z) =
        A ^ n * (|t| ^ n / n.factorial * (C * (1 + ((R : ℝ) * n) ^ 2))) := by
      intro n
      simp only [hB]
      rw [tsum_mul_right, jumpPow_moment0]
    simp only [hrow]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (4 * |t| * A)).mul_left (C * (1 + (R : ℝ) ^ 2)))
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hn := sq_le_four_pow n
    have h1 : C * (1 + ((R : ℝ) * n) ^ 2) ≤ C * (1 + (R : ℝ) ^ 2) * 4 ^ n := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [mul_pow, add_mul, one_mul]
      gcongr
    calc A ^ n * (|t| ^ n / n.factorial * (C * (1 + ((R : ℝ) * n) ^ 2))) ≤
        A ^ n * (|t| ^ n / n.factorial * (C * (1 + (R : ℝ) ^ 2) * 4 ^ n)) := by gcongr
      _ = C * (1 + (R : ℝ) ^ 2) * ((4 * |t| * A) ^ n / n.factorial) := by
        rw [mul_pow, mul_pow]
        ring
  have hGs : Summable G := Summable.of_norm_bounded hBs hGB
  have hrow : ∀ n : ℕ, HasSum (fun z => G (n, z))
      ((t ^ n / n.factorial) • ∑' z, jumpPow R a n z • F z) := by
    intro n
    have := (summable_jumpPow_smul (R := R) (a := a) n F).hasSum.const_smul (t ^ n / n.factorial)
    simpa only [hG, mul_smul] using this
  have hcol : ∀ z : ℤ, HasSum (fun n => G (n, z))
      ((∑' n : ℕ, t ^ n / n.factorial * jumpPow R a n z) • F z) :=
    fun z => (summable_series_jumpPow ha t z).hasSum.smul_const (F z)
  have h1 := hGs.hasSum.prod_fiberwise hrow
  have h2 : HasSum (G ∘ Equiv.prodComm ℤ ℕ) (∑' p, G p) :=
    (Equiv.prodComm ℤ ℕ).hasSum_iff.2 hGs.hasSum
  have h3 := h2.prod_fiberwise
    (g := fun z => (∑' n : ℕ, t ^ n / n.factorial * jumpPow R a n z) • F z)
    (fun z => hcol z)
  rw [h1.tsum_eq]
  exact h3

/-! ### Differentiating the Poisson series -/

theorem hasDerivAt_expSeries (b : ℕ → ℝ) (B : ℝ) (hb : ∀ n, |b n| ≤ B ^ n) (t : ℝ) :
    HasDerivAt (fun s => ∑' n : ℕ, s ^ n / n.factorial * b n)
      (∑' n : ℕ, t ^ n / n.factorial * b (n + 1)) t := by
  set K := 2 * (|t| + 1) * |B| with hK
  have hb' : ∀ n, |b n| ≤ |B| ^ n := fun n =>
    (hb n).trans (by rw [← abs_pow]; exact le_abs_self _)
  have hderiv : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun s => s ^ n / n.factorial * b n)
      ((n : ℝ) * y ^ (n - 1) / n.factorial * b n) y := fun n y =>
    ((hasDerivAt_pow n y).div_const _).mul_const _
  have hbound : ∀ (n : ℕ), ∀ y ∈ Metric.ball t 1,
      ‖(n : ℝ) * y ^ (n - 1) / n.factorial * b n‖ ≤ K ^ n / n.factorial := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' : |y| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub y t
      linarith
    have h1 : |y| ^ (n - 1) ≤ (|t| + 1) ^ n :=
      (pow_le_pow_left₀ (abs_nonneg _) hy' _).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.sub_le n 1))
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, hK,
      mul_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hf]
    exact mul_le_mul (mul_le_mul h2 h1 (by positivity) (by positivity)) (hb' n) (abs_nonneg _)
      (by positivity)
  have hsum0 : Summable fun n : ℕ => t ^ n / n.factorial * b n := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|t| * |B|)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hb' n) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial K)
    Metric.isOpen_ball (convex_ball t 1).isPreconnected (fun n y _ => hderiv n y) hbound
    (Metric.mem_ball_self one_pos) hsum0 (Metric.mem_ball_self one_pos)
  refine h.congr_deriv ?_
  have hs : Summable fun n : ℕ => (n : ℝ) * t ^ (n - 1) / n.factorial * b n :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial K)
      fun n => hbound n t (Metric.mem_ball_self one_pos)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel]
  congr 1
  funext n
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

/-! ### Generating functions of the moments -/

theorem hasSum_moment0_series (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * ∑' z, jumpPow R a n z)
    (Real.exp ((∑ y ∈ window R, a y) * t)) := by
  have := hasSum_exp_real ((∑ y ∈ window R, a y) * t)
  convert this using 1
  funext n
  rw [jumpPow_moment0, mul_pow]
  ring

theorem hasSum_moment1_series (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * ∑' z, jumpPow R a n z * (z : ℝ))
      (t * (∑ y ∈ window R, a y * y) * Real.exp ((∑ y ∈ window R, a y) * t)) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h0 : ∑' z, jumpPow R a 0 z * (z : ℝ) = 0 := by
    simpa using tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, h0, mul_zero, sub_zero]
  have := (hasSum_exp_real ((∑ y ∈ window R, a y) * t)).mul_left (t * ∑ y ∈ window R, a y * y)
  convert this using 1
  funext n
  rw [jumpPow_moment1]
  have e := pow_div_factorial_succ t n
  rw [mul_pow]
  calc t ^ (n + 1) / ((n + 1).factorial : ℝ) *
        ((n + 1) * (∑ y ∈ window R, a y) ^ n * ∑ y ∈ window R, a y * y) =
      (t ^ (n + 1) / ((n + 1).factorial : ℝ) * (n + 1)) *
        ((∑ y ∈ window R, a y) ^ n * ∑ y ∈ window R, a y * y) := by ring
    _ = _ := by rw [e]; ring

theorem hasSum_moment2_series (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * ∑' z, jumpPow R a n z * (z : ℝ) ^ 2)
      ((t * (∑ y ∈ window R, a y * (y : ℝ) ^ 2) + t ^ 2 * (∑ y ∈ window R, a y * y) ^ 2) *
        Real.exp ((∑ y ∈ window R, a y) * t)) := by
  set A := ∑ y ∈ window R, a y
  set A1 := ∑ y ∈ window R, a y * (y : ℝ)
  set A2 := ∑ y ∈ window R, a y * (y : ℝ) ^ 2
  refine (hasSum_nat_add_iff' 2).1 ?_
  have h0 : ∑' z, jumpPow R a 0 z * (z : ℝ) ^ 2 = 0 := by
    have h := tsum_jumpPow_zero_smul (R := R) (a := a) (fun z => (z : ℝ) ^ 2)
    simp only [smul_eq_mul, Int.cast_zero] at h
    rw [h]
    norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, h0, mul_zero,
    zero_add, jumpPow_moment2_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  -- the shifted exponential series
  have hE1 : HasSum (fun n : ℕ => (A * t) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (A * t) - 1) := by
    have := (hasSum_nat_add_iff' 1).2 (hasSum_exp_real (A * t))
    simpa using this
  have := (hE1.mul_left (t * A2)).add ((hasSum_exp_real (A * t)).mul_left (t ^ 2 * A1 ^ 2))
  convert this using 1
  · funext n
    rw [jumpPow_moment2]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · ring

/-! ### The compound Poisson walk on `ℤ` -/

section Walk

variable (R : ℕ) (c : ℤ → ℝ)

/-- The jump rates `c_y`, `y ≠ 0`, with the diagonal rate removed. -/
def jumpRate (z : ℤ) : ℝ := if z = 0 then 0 else c z

/-- The total jump rate `λ = Σ_{y ≠ 0} c_y`. -/
def totalRate : ℝ := ∑ y ∈ window R, jumpRate c y

/-- `S_t(z) = Σ_n (tⁿ/n!) a^{*n}(z)` for the jump rates `a`. -/
def poissonSeries (t : ℝ) (z : ℤ) : ℝ :=
  ∑' n : ℕ, t ^ n / n.factorial * jumpPow R (jumpRate c) n z

/-- The transition probabilities `P_t(z) = e^{-λt} S_t(z)` of the walk on `ℤ` with jump rates
`c_y`. -/
def liftKernel (t : ℝ) (z : ℤ) : ℝ := Real.exp (-(totalRate R c) * t) * poissonSeries R c t z

variable {R c}

theorem jumpRate_nonneg (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (y : ℤ) : 0 ≤ jumpRate c y := by
  unfold jumpRate
  split_ifs with h
  · exact le_rfl
  · exact hc0 y h

theorem totalRate_nonneg (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) : 0 ≤ totalRate R c :=
  Finset.sum_nonneg fun y _ => jumpRate_nonneg hc0 y

theorem zero_mem_window : (0 : ℤ) ∈ window R := by
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- `c_y = a_y + c_0 δ_{y,0}`. -/
theorem rate_eq_jumpRate (y : ℤ) : c y = jumpRate c y + if y = 0 then c 0 else 0 := by
  unfold jumpRate
  split_ifs with h
  · rw [h, zero_add]
  · rw [add_zero]

theorem totalRate_eq (hcs : ∑ y ∈ window R, c y = 0) : totalRate R c = -c 0 := by
  have h := hcs
  rw [Finset.sum_congr rfl fun y _ => rate_eq_jumpRate (c := c) y, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ _ _] at h
  simp only [zero_mem_window, ↓reduceIte] at h
  unfold totalRate
  linarith

theorem sum_rate_mul (hcs : ∑ y ∈ window R, c y = 0) (f : ℤ → ℝ) :
    ∑ y ∈ window R, c y * f y = ∑ y ∈ window R, jumpRate c y * f y - totalRate R c * f 0 := by
  have h : ∀ y ∈ window R, c y * f y = jumpRate c y * f y + if y = 0 then c 0 * f 0 else 0 := by
    intro y _
    unfold jumpRate
    split_ifs with hy
    · rw [hy]; ring
    · ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq' (window R) 0]
  simp only [zero_mem_window, ↓reduceIte]
  rw [totalRate_eq hcs]
  ring

theorem jumpRate_mul_self (y : ℤ) : jumpRate c y * (y : ℝ) = c y * y := by
  unfold jumpRate
  split_ifs with h
  · simp [h]
  · rfl

theorem abs_jumpPow_le (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (n : ℕ) (z : ℤ) :
    |jumpPow R (jumpRate c) n z| ≤ totalRate R c ^ n := by
  rw [abs_of_nonneg (jumpPow_nonneg (jumpRate_nonneg hc0) n z)]
  exact jumpPow_le (jumpRate_nonneg hc0) n z

theorem liftKernel_zero (z : ℤ) : liftKernel R c 0 z = pointMass z := by
  unfold liftKernel poissonSeries
  rw [mul_zero, Real.exp_zero, one_mul, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp [jumpPow_zero]

theorem liftKernel_nonneg (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    0 ≤ liftKernel R c t z :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n =>
    mul_nonneg (by positivity) (jumpPow_nonneg (jumpRate_nonneg hc0) n z))

/-- **Forward equation** `d/dt P_t(z) = Σ_y c_y P_t(z - y)`. -/
theorem hasDerivAt_liftKernel (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (hcs : ∑ y ∈ window R, c y = 0)
    (t : ℝ) (z : ℤ) :
    HasDerivAt (fun s => liftKernel R c s z)
      (∑ y ∈ window R, c y * liftKernel R c t (z - y)) t := by
  have ha := jumpRate_nonneg hc0
  have hS : HasDerivAt (fun s => poissonSeries R c s z)
      (∑ y ∈ window R, jumpRate c y * poissonSeries R c t (z - y)) t := by
    have h := hasDerivAt_expSeries (fun n => jumpPow R (jumpRate c) n z) (totalRate R c)
      (fun n => abs_jumpPow_le hc0 n z) t
    refine h.congr_deriv ?_
    simp only [jumpPow_succ, jumpConv, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun y _ => ?_]
    · refine Finset.sum_congr rfl fun y _ => ?_
      unfold poissonSeries
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    · have := (summable_series_jumpPow (R := R) ha t (z - y)).mul_left (jumpRate c y)
      refine this.congr fun n => ?_
      ring
  have hE : HasDerivAt (fun s => Real.exp (-(totalRate R c) * s))
      (Real.exp (-(totalRate R c) * t) * (-(totalRate R c) * 1)) t :=
    ((hasDerivAt_id t).const_mul _).exp
  refine (hE.mul hS).congr_deriv ?_
  rw [sum_rate_mul hcs]
  unfold liftKernel
  simp only [sub_zero, Finset.mul_sum]
  rw [mul_one]
  have : ∀ y ∈ window R,
      jumpRate c y * (Real.exp (-totalRate R c * t) * poissonSeries R c t (z - y))
      = Real.exp (-totalRate R c * t) * (jumpRate c y * poissonSeries R c t (z - y)) :=
    fun y _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

/-- Sums against `P_t` of functions of at most quadratic growth. -/
theorem hasSum_liftKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (t : ℝ) (F : ℤ → E) (C : ℝ)
    (hF : ∀ z, ‖F z‖ ≤ C * (1 + (z : ℝ) ^ 2)) :
    HasSum (fun z => liftKernel R c t z • F z)
      (Real.exp (-(totalRate R c) * t) •
        ∑' n : ℕ, (t ^ n / n.factorial) • ∑' z, jumpPow R (jumpRate c) n z • F z) := by
  have h := (hasSum_poisson_series (R := R) (jumpRate_nonneg hc0) t F C hF).const_smul
    (Real.exp (-(totalRate R c) * t))
  simpa only [liftKernel, poissonSeries, mul_smul] using h

theorem hasSum_liftKernel_one (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (t : ℝ) :
    HasSum (fun z => liftKernel R c t z) 1 := by
  have h := hasSum_liftKernel (R := R) hc0 t (fun _ => (1 : ℝ)) 1 (fun z => by
    rw [norm_one, one_mul]; nlinarith [sq_nonneg (z : ℝ)])
  simp only [smul_eq_mul, mul_one] at h
  rwa [(hasSum_moment0_series (R := R) (a := jumpRate c) t).tsum_eq, ← Real.exp_add, totalRate,
    neg_mul, neg_add_cancel, Real.exp_zero] at h

theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]

/-- The mean `t Σ_y y c_y`. -/
theorem hasSum_liftKernel_mean (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (t : ℝ) :
    HasSum (fun z : ℤ => (z : ℝ) * liftKernel R c t z) (t * ∑ y ∈ window R, (y : ℝ) * c y) := by
  have h := hasSum_liftKernel (R := R) hc0 t (fun z => (z : ℝ)) 1 (fun z => by
    rw [Real.norm_eq_abs]; exact abs_le_one_add_sq _)
  simp only [smul_eq_mul] at h
  rw [(hasSum_moment1_series (R := R) (a := jumpRate c) t).tsum_eq] at h
  convert h using 1
  · funext z; ring
  · have e : ∑ y ∈ window R, (y : ℝ) * c y = ∑ y ∈ window R, jumpRate c y * y :=
      Finset.sum_congr rfl fun y _ => by rw [jumpRate_mul_self, mul_comm]
    rw [e, totalRate]
    have := Real.exp_add (-(∑ y ∈ window R, jumpRate c y) * t) ((∑ y ∈ window R, jumpRate c y) * t)
    rw [neg_mul, neg_add_cancel, Real.exp_zero] at this
    rw [neg_mul]
    linear_combination (t * ∑ y ∈ window R, jumpRate c y * y) * this

/-- The second moment `t Σ_y y² c_y + (t Σ_y y c_y)²`. -/
theorem hasSum_liftKernel_sq (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (t : ℝ) :
    HasSum (fun z : ℤ => (z : ℝ) ^ 2 * liftKernel R c t z)
      (t * ∑ y ∈ window R, (y : ℝ) ^ 2 * c y + (t * ∑ y ∈ window R, (y : ℝ) * c y) ^ 2) := by
  have h := hasSum_liftKernel (R := R) hc0 t (fun z => (z : ℝ) ^ 2) 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
  simp only [smul_eq_mul] at h
  rw [(hasSum_moment2_series (R := R) (a := jumpRate c) t).tsum_eq] at h
  convert h using 1
  · funext z; ring
  · have e : ∑ y ∈ window R, (y : ℝ) * c y = ∑ y ∈ window R, jumpRate c y * y :=
      Finset.sum_congr rfl fun y _ => by rw [jumpRate_mul_self, mul_comm]
    have e2 : ∑ y ∈ window R, (y : ℝ) ^ 2 * c y = ∑ y ∈ window R, jumpRate c y * (y : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold jumpRate
      split_ifs with hy
      · simp [hy]
      · ring
    rw [e, e2, totalRate]
    have := Real.exp_add (-(∑ y ∈ window R, jumpRate c y) * t) ((∑ y ∈ window R, jumpRate c y) * t)
    rw [neg_mul, neg_add_cancel, Real.exp_zero] at this
    rw [neg_mul]
    linear_combination (t * ∑ y ∈ window R, jumpRate c y * (y : ℝ) ^ 2 +
      t ^ 2 * (∑ y ∈ window R, jumpRate c y * y) ^ 2) * this

/-- The characteristic function `Σ_z P_t(z) e^{isz} = exp(t Σ_y c_y (e^{isy} - 1))`. -/
theorem hasSum_liftKernel_fourier (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z)
    (t s : ℝ) :
    HasSum (fun z => (liftKernel R c t z : ℂ) * Complex.exp (Complex.I * s * z))
      (Complex.exp (t * ∑ y ∈ window R, (c y : ℂ) * (Complex.exp (Complex.I * s * y) - 1))) := by
  have h := hasSum_liftKernel (R := R) hc0 t (fun z => Complex.exp (Complex.I * s * z)) 1
    (fun z => by
      rw [show Complex.I * s * z = ((s * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      nlinarith [sq_nonneg (z : ℝ)])
  simp only [fourier_jumpPow] at h
  simp only [Complex.real_smul] at h
  set A : ℂ := ∑ y ∈ window R, (jumpRate c y : ℂ) * Complex.exp (Complex.I * s * y) with hA
  have hser : ∑' n : ℕ, ((t ^ n / n.factorial : ℝ) : ℂ) * A ^ n = Complex.exp (t * A) := by
    refine ((hasSum_exp_complex (t * A)).congr_fun fun n => ?_).tsum_eq
    push_cast
    ring
  rw [hser] at h
  convert h using 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [totalRate, hA]
  push_cast
  rw [mul_comm (-(∑ y ∈ window R, (jumpRate c y : ℂ))), ← mul_add, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold jumpRate
  split_ifs with hy
  · simp [hy]
  · ring

end Walk

/-! ### Variance and central limit theorem -/

section CLT

variable {R : ℕ} {c : ℤ → ℝ}

/-- The variance `t Σ_y y² c_y`. -/
theorem hasSum_liftKernel_var (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (t : ℝ) :
    HasSum (fun z : ℤ => ((z : ℝ) - t * ∑ y ∈ window R, (y : ℝ) * c y) ^ 2 * liftKernel R c t z)
      (t * ∑ y ∈ window R, (y : ℝ) ^ 2 * c y) := by
  set m := ∑ y ∈ window R, (y : ℝ) * c y
  have h := ((hasSum_liftKernel_sq (R := R) hc0 t).sub
    ((hasSum_liftKernel_mean (R := R) hc0 t).mul_left (2 * (t * m)))).add
    ((hasSum_liftKernel_one (R := R) hc0 t).mul_left ((t * m) ^ 2))
  convert h using 1
  · funext z; ring
  · ring

/-- `t (e^{iv/√t} - 1) - i v √t → -v²/2`. -/
theorem tendsto_clt_exponent (v : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ) * (Complex.exp (Complex.I * ((v / √t : ℝ) : ℂ)) - 1) -
      Complex.I * v * (√t : ℝ)) atTop (𝓝 (-((v : ℂ) ^ 2) / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => |v| ^ 3 / √t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (v ^ 2 + 1)] with t ht
  have ht0 : 0 < t := by nlinarith [sq_nonneg v]
  have hr0 : 0 < √t := Real.sqrt_pos.2 ht0
  have htr : t = √t ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hw1 : |v / √t| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0]
    exact Real.abs_le_sqrt (by linarith)
  set r := √t with hr
  set w : ℝ := v / r with hw
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have key : (t : ℂ) * (Complex.exp (Complex.I * (w : ℂ)) - 1) - Complex.I * v * (r : ℂ) -
      (-((v : ℂ) ^ 2) / 2) = (t : ℂ) * (Complex.exp (Complex.I * w) -
        ∑ m ∈ Finset.range 3, (Complex.I * w) ^ m / m.factorial) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul,
      Nat.cast_ofNat, div_one]
    rw [show (t : ℂ) = (r : ℂ) ^ 2 by rw [htr]; push_cast; ring,
      show (w : ℂ) = (v : ℂ) / r by rw [hw]; push_cast; ring]
    field_simp
    linear_combination (v : ℂ) ^ 2 * Complex.I_sq
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hb := Complex.exp_bound (x := Complex.I * w) (by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hw1)
    (n := 3) (by norm_num)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hb
  norm_num at hb
  calc t * ‖Complex.exp (Complex.I * w) -
        ∑ m ∈ Finset.range 3, (Complex.I * w) ^ m / m.factorial‖ ≤ t * (|w| ^ 3 * (2 / 9)) := by
        gcongr
    _ = (2 / 9) * (|v| ^ 3 / r) := by
        rw [hw, abs_div, abs_of_pos hr0, htr]
        field_simp
    _ ≤ |v| ^ 3 / r := by
        have : 0 ≤ |v| ^ 3 / r := div_nonneg (pow_nonneg (abs_nonneg v) 3) hr0.le
        linarith

/-- The probability mass function of a nonnegative summable family of total mass one. -/
def pmfOfReal (p : ℤ → ℝ) (h0 : ∀ z, 0 ≤ p z) (h1 : HasSum p 1) : PMF ℤ :=
  ⟨fun z => ENNReal.ofReal (p z), by
    have h := ENNReal.ofReal_tsum_of_nonneg h0 h1.summable
    rw [h1.tsum_eq, ENNReal.ofReal_one] at h
    rw [h]
    exact CompleteLattice.summable.hasSum⟩

theorem integral_map_pmfOfReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℤ → ℝ) (h0 : ∀ z, 0 ≤ p z) (h1 : HasSum p 1) (φ : ℤ → ℝ)
    (f : ℝ → E) (hf : Continuous f) (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫ x, f x ∂((pmfOfReal p h0 h1).toMeasure.map φ) = ∑' z, p z • f (φ z) := by
  rw [integral_map (measurable_of_countable φ).aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ (Integrable.of_bound
      StronglyMeasurable.of_discrete.aestronglyMeasurable
      M (ae_of_all _ fun z => hM (φ z)))]
  congr 1
  funext z
  rw [show (pmfOfReal p h0 h1) z = ENNReal.ofReal (p z) from rfl, ENNReal.toReal_ofReal (h0 z)]

variable (R c) in
/-- The law of `(X_t - t m) / √t` for the walk `X_t` on `ℤ` started at `0` (a point mass for
`t < 0`). -/
def lawAt (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (m t : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 ≤ t then
    ⟨(pmfOfReal (liftKernel R c t) (liftKernel_nonneg hc0 h)
      (hasSum_liftKernel_one hc0 t)).toMeasure.map (fun z : ℤ => ((z : ℝ) - t * m) / √t),
      inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem integral_lawAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) (hf : Continuous f)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫ x, f x ∂(lawAt R c hc0 m t : Measure ℝ) =
      ∑' z, liftKernel R c t z • f (((z : ℝ) - t * m) / √t) := by
  simp only [lawAt, ht, ↓reduceDIte]
  exact integral_map_pmfOfReal _ _ _ _ f hf M hM

theorem charFun_lawAt (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    charFun (lawAt R c hc0 (∑ y ∈ window R, (y : ℝ) * c y) t : Measure ℝ) θ =
      Complex.exp (∑ y ∈ window R, (c y : ℂ) * ((t : ℂ) *
        (Complex.exp (Complex.I * ((θ * y / √t : ℝ) : ℂ)) - 1) -
          Complex.I * ((θ * y : ℝ) : ℂ) * (√t : ℝ))) := by
  set m := ∑ y ∈ window R, (y : ℝ) * c y with hm
  rw [charFun_apply_real, integral_lawAt hc0 m ht.le _ (by fun_prop) 1 (fun x => by
    rw [show (θ : ℂ) * x * Complex.I = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])]
  have hr0 : 0 < √t := Real.sqrt_pos.2 ht
  have hrC : ((√t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have htr : (t : ℂ) = ((√t : ℝ) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt ht.le).symm
  have e : ∀ z : ℤ, liftKernel R c t z • Complex.exp (θ * ((((z : ℝ) - t * m) / √t : ℝ) : ℂ) *
      Complex.I) = ((liftKernel R c t z : ℂ) * Complex.exp (Complex.I * ((θ / √t : ℝ) : ℂ) * z)) *
        Complex.exp (-(Complex.I * θ * m * ((√t : ℝ) : ℂ))) := by
    intro z
    rw [Complex.real_smul, mul_assoc (liftKernel R c t z : ℂ) (Complex.exp _) (Complex.exp _),
      ← Complex.exp_add]
    congr 2
    push_cast
    rw [htr]
    field_simp
    ring
  simp only [e]
  rw [tsum_mul_right, (hasSum_liftKernel_fourier hc0 t (θ / √t)).tsum_eq, ← Complex.exp_add]
  congr 1
  rw [hm]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show Complex.I * ((θ : ℂ) / ((√t : ℝ) : ℂ)) * (y : ℂ) =
    Complex.I * ((θ : ℂ) * y / ((√t : ℝ) : ℂ)) by ring]
  ring

theorem tendsto_charFun_lawAt (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (θ : ℝ) :
    Tendsto (fun t => charFun (lawAt R c hc0 (∑ y ∈ window R, (y : ℝ) * c y) t : Measure ℝ) θ)
      atTop (𝓝 (Complex.exp (-((∑ y ∈ window R, (y : ℝ) ^ 2 * c y : ℝ) : ℂ) * θ ^ 2 / 2))) := by
  have h := (Complex.continuous_exp.tendsto _).comp (tendsto_finsetSum (window R) fun y _ =>
    (tendsto_clt_exponent (θ * y)).const_mul (c y : ℂ))
  have hlim : ∑ y ∈ window R, (c y : ℂ) * (-(((θ * y : ℝ) : ℂ) ^ 2) / 2) =
      -((∑ y ∈ window R, (y : ℝ) ^ 2 * c y : ℝ) : ℂ) * θ ^ 2 / 2 := by
    push_cast
    simp only [neg_mul, neg_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, charFun_lawAt hc0 ht]

end CLT

/-! ### The central limit theorem -/

section CLTMain

variable {R : ℕ} {c : ℤ → ℝ}

theorem liftVariance_pos (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (hcR : ∀ z : ℤ, (R : ℤ) < |z| → c z = 0)
    (hcs : ∑ y ∈ window R, c y = 0) (hpos : ∃ z, 0 < c z) :
    0 < ∑ y ∈ window R, (y : ℝ) ^ 2 * c y := by
  obtain ⟨z, hz⟩ := hpos
  have hz0 : z ≠ 0 := by
    rintro rfl
    have h1 := totalRate_eq (R := R) hcs
    have h2 := totalRate_nonneg (R := R) hc0
    linarith
  have hzW : z ∈ window R := by
    rw [Finset.mem_Icc]
    by_contra h
    have : (R : ℤ) < |z| := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl h)
    exact absurd (hcR z this) hz.ne'
  have hnn : ∀ y ∈ window R, 0 ≤ (y : ℝ) ^ 2 * c y := fun y _ => by
    by_cases hy : y = 0
    · simp [hy]
    · exact mul_nonneg (sq_nonneg _) (hc0 y hy)
  have hz2 : 0 < (z : ℝ) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by exact_mod_cast hz0)))
  calc 0 < (z : ℝ) ^ 2 * c z := mul_pos hz2 hz
    _ ≤ _ := Finset.single_le_sum hnn hzW

/-- **Central limit theorem** for the walk on `ℤ`: `(X_t - t m)/√t` converges in law to the
centred Gaussian of variance `Σ_y y² c_y`. -/
theorem liftKernel_clt (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (hcR : ∀ z : ℤ, (R : ℤ) < |z| → c z = 0)
    (hcs : ∑ y ∈ window R, c y = 0) (hpos : ∃ z, 0 < c z) (f : ℝ → ℝ) (hf : Continuous f)
    (hM : ∃ M, ∀ u, |f u| ≤ M) :
    Tendsto (fun t : ℝ => ∑' z : ℤ, liftKernel R c t z *
        f (((z : ℝ) - t * ∑ y ∈ window R, (y : ℝ) * c y) / √t)) atTop
      (𝓝 (∫ u, f u * Real.exp (-u ^ 2 / (2 * ∑ y ∈ window R, (y : ℝ) ^ 2 * c y)) /
        √(2 * Real.pi * ∑ y ∈ window R, (y : ℝ) ^ 2 * c y))) := by
  obtain ⟨M, hM⟩ := hM
  set m := ∑ y ∈ window R, (y : ℝ) * c y with hm
  set s2 := ∑ y ∈ window R, (y : ℝ) ^ 2 * c y with hs2
  have hσ : 0 < s2 := liftVariance_pos hc0 hcR hcs hpos
  let v : NNReal := ⟨s2, hσ.le⟩
  have hv : (v : ℝ) = s2 := rfl
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have hFM : ∀ x, ‖f x‖ ≤ M := fun x => by rw [Real.norm_eq_abs]; exact hM x
  let F : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hFM
  have hγ : ∫ u, F u ∂(γ : Measure ℝ) =
      ∫ u, f u * Real.exp (-u ^ 2 / (2 * s2)) / √(2 * Real.pi * s2) := by
    show ∫ u, f u ∂(gaussianReal 0 v) = _
    rw [integral_gaussianReal_eq_integral_smul (by
      intro h
      have := congrArg NNReal.toReal h
      rw [hv, NNReal.coe_zero] at this
      linarith)]
    congr 1
    funext u
    rw [gaussianPDFReal_def]
    simp only [smul_eq_mul, hv, sub_zero]
    ring
  rw [← hγ]
  refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
  have hlaw : Tendsto (fun k => lawAt R c hc0 m (x k)) atTop (𝓝 γ) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro θ
    have h := (tendsto_charFun_lawAt (R := R) hc0 θ).comp hx
    have hg : charFun (γ : Measure ℝ) θ = Complex.exp (-((s2 : ℝ) : ℂ) * θ ^ 2 / 2) := by
      show charFun (gaussianReal 0 v) θ = _
      rw [charFun_gaussianReal, hv]
      congr 1
      push_cast
      ring
    rw [hg]
    exact h
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlaw F
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 0)] with k hk
  rw [Function.comp_apply, integral_lawAt hc0 m hk F F.continuous M hFM]
  rfl

end CLTMain

open Matrix

/-! ### Integer displacements on the ring -/

section RingAdd

theorem ringAdd_val_int {L : ℕ} (x : Fin L) (z : ℤ) :
    ((ringAdd x z : ℕ) : ℤ) = ((x : ℕ) + z) % (L : ℤ) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast x.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')

theorem ringAdd_zero {L : ℕ} (x : Fin L) : ringAdd x 0 = x := by
  apply Fin.ext
  have h := ringAdd_val_int x 0
  rw [add_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)] at h
  exact_mod_cast h

variable {m : ℕ}

theorem ringAdd_eq_add (x : Fin (m + 1)) (z : ℤ) :
    ringAdd x z = x + ringAdd (0 : Fin (m + 1)) z := by
  apply Fin.ext
  rw [Fin.val_add]
  have h1 := ringAdd_val_int x z
  have h2 := ringAdd_val_int (0 : Fin (m + 1)) z
  rw [Fin.val_zero, Nat.cast_zero, zero_add] at h2
  push_cast at h1 h2
  have : ((ringAdd x z : ℕ) : ℤ) =
      ((((x : ℕ) + (ringAdd (0 : Fin (m + 1)) z : ℕ)) % (m + 1) : ℕ) : ℤ) := by
    rw [h1]
    push_cast
    rw [h2, Int.add_emod_emod]
  exact_mod_cast this

theorem ringAdd_add (x : Fin (m + 1)) (u w : ℤ) :
    ringAdd x (u + w) = ringAdd x u + ringAdd (0 : Fin (m + 1)) w := by
  rw [ringAdd_eq_add, ringAdd_eq_add x u, add_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  have h1 := ringAdd_val_int (0 : Fin (m + 1)) (u + w)
  have h2 := ringAdd_val_int (0 : Fin (m + 1)) u
  have h3 := ringAdd_val_int (0 : Fin (m + 1)) w
  simp only [Fin.val_zero, Nat.cast_zero, zero_add] at h1 h2 h3
  push_cast at h1 h2 h3
  have : ((ringAdd (0 : Fin (m + 1)) (u + w) : ℕ) : ℤ) =
      ((((ringAdd (0 : Fin (m + 1)) u : ℕ) + (ringAdd (0 : Fin (m + 1)) w : ℕ)) % (m + 1) : ℕ) :
        ℤ) := by
    rw [h1]
    push_cast
    rw [h2, h3, ← Int.add_emod]
  exact_mod_cast this

theorem ringAdd_injOn {R : ℕ} (hR : 2 * R < m + 1) :
    Set.InjOn (ringAdd (0 : Fin (m + 1))) (window R : Set ℤ) := by
  intro z hz z' hz' h
  rw [Finset.coe_Icc, Set.mem_Icc] at hz hz'
  have h1 := ringAdd_val_int (0 : Fin (m + 1)) z
  have h2 := ringAdd_val_int (0 : Fin (m + 1)) z'
  rw [h] at h1
  rw [h1] at h2
  simp only [Fin.val_zero, Nat.cast_zero, zero_add] at h2
  have hdvd : ((m + 1 : ℕ) : ℤ) ∣ z' - z := Int.ModEq.dvd h2
  have habs : |z' - z| < ((m + 1 : ℕ) : ℤ) := by
    rw [abs_lt]
    push_cast
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

theorem mem_image_of_mem_window {R : ℕ} (x₀ w : Fin (m + 1))
    (h : x₀ + w ∈ {j | ∃ z : ℤ, |z| ≤ (R : ℤ) ∧ ringAdd x₀ z = j}) :
    w ∈ (window R).image (ringAdd (0 : Fin (m + 1))) := by
  obtain ⟨z, hz, hzj⟩ := h
  rw [ringAdd_eq_add] at hzj
  rw [Finset.mem_image]
  exact ⟨z, by rw [Finset.mem_Icc]; exact abs_le.1 hz, add_left_cancel hzj⟩

end RingAdd

/-! ### Operators acting on a window -/

section Window

variable {d L : ℕ}

theorem ntrace_siteOp_lie_mul {S : Set (Fin L)} {Z : Op d L} (hZ : ActsOn S Z) {j : Fin L}
    (hj : j ∉ S) (A B : Matrix (Fin d) (Fin d) ℂ) : ntrace (siteOp j ⁅A, B⁆ * Z) = 0 := by
  rw [← siteOp_lie, Ring.lie_def, Matrix.sub_mul, ntrace_sub, sub_eq_zero]
  rw [Matrix.mul_assoc (siteOp j B) (siteOp j A) Z, ntrace_mul_comm (siteOp j B) (siteOp j A * Z),
    Matrix.mul_assoc (siteOp j A) Z (siteOp j B), hZ j hj B,
    ← Matrix.mul_assoc (siteOp j A) (siteOp j B) Z]

/-- A traceless one-site operator outside the window is orthogonal to an operator acting on
the window. -/
theorem ntrace_siteOp_diagonal_mul (hd : 0 < d) {S : Set (Fin L)} {Z : Op d L} (hZ : ActsOn S Z)
    {j : Fin L} (hj : j ∉ S) (lam : Fin d → ℂ) (hlam : ∑ a, lam a = 0) :
    ntrace (siteOp j (diagonal lam) * Z) = 0 := by
  have hq : diagonal lam = ∑ a, lam a • ⁅unit a ⟨0, hd⟩, unit ⟨0, hd⟩ a⁆ := by
    simp only [lie_unit_unit, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam,
      zero_smul, sub_zero]
    exact diagonal_eq_sum_unit lam
  rw [hq, siteOp_sum, Finset.sum_mul, ntrace_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [siteOp_smul, Matrix.smul_mul, ntrace_smul, ntrace_siteOp_lie_mul hZ hj, mul_zero]

end Window

/-! ### Projection of the walk on `ℤ` to the ring -/

section Projection

variable {m R : ℕ} {c : ℤ → ℝ}

/-- The indicator of the integers `z` with `x₀ + z = y` on the ring. -/
def fiberInd (x₀ y : Fin (m + 1)) (z : ℤ) : ℝ := if ringAdd x₀ z = y then 1 else 0

theorem fiberInd_nonneg (x₀ y : Fin (m + 1)) (z : ℤ) : 0 ≤ fiberInd x₀ y z := by
  unfold fiberInd
  split_ifs <;> norm_num

theorem fiberInd_le (x₀ y : Fin (m + 1)) (z : ℤ) : fiberInd x₀ y z ≤ 1 := by
  unfold fiberInd
  split_ifs <;> norm_num

theorem fiberInd_add (x₀ y : Fin (m + 1)) (u w : ℤ) :
    fiberInd x₀ y (u + w) = fiberInd x₀ (y - ringAdd (0 : Fin (m + 1)) w) u := by
  unfold fiberInd
  rw [ringAdd_add]
  simp only [eq_sub_iff_add_eq]

variable (R) in
/-- `b_n(y) = Σ_{z : x₀ + z = y} a^{*n}(z)`. -/
def projPow (a : ℤ → ℝ) (x₀ : Fin (m + 1)) (n : ℕ) (y : Fin (m + 1)) : ℝ :=
  ∑' z, jumpPow R a n z • fiberInd x₀ y z

theorem projPow_succ {a : ℤ → ℝ} (x₀ y : Fin (m + 1)) (n : ℕ) :
    projPow R a x₀ (n + 1) y =
      ∑ w ∈ window R, a w * projPow R a x₀ n (y - ringAdd (0 : Fin (m + 1)) w) := by
  unfold projPow
  rw [jumpPow_succ, tsum_jumpConv (jumpPow_supp (R := R) (a := a) n)]
  simp only [fiberInd_add, smul_eq_mul]

theorem projPow_nonneg {a : ℤ → ℝ} (ha : ∀ y, 0 ≤ a y) (x₀ y : Fin (m + 1)) (n : ℕ) :
    0 ≤ projPow R a x₀ n y :=
  tsum_nonneg fun z => smul_nonneg (jumpPow_nonneg ha n z) (fiberInd_nonneg x₀ y z)

theorem projPow_le {a : ℤ → ℝ} (ha : ∀ y, 0 ≤ a y) (x₀ y : Fin (m + 1)) (n : ℕ) :
    projPow R a x₀ n y ≤ (∑ y ∈ window R, a y) ^ n := by
  rw [← jumpPow_moment0]
  refine Summable.tsum_le_tsum (fun z => ?_) (summable_jumpPow_smul (R := R) (a := a) n _)
    (summable_jumpPow (R := R) (a := a) n)
  rw [smul_eq_mul]
  exact mul_le_of_le_one_right (jumpPow_nonneg ha n z) (fiberInd_le x₀ y z)

theorem projPow_zero {a : ℤ → ℝ} (x₀ y : Fin (m + 1)) :
    projPow R a x₀ 0 y = if x₀ = y then 1 else 0 := by
  unfold projPow
  rw [tsum_jumpPow_zero_smul]
  unfold fiberInd
  rw [ringAdd_zero]

theorem summable_expSeries (b : ℕ → ℝ) (B : ℝ) (hb : ∀ n, |b n| ≤ B ^ n) (t : ℝ) :
    Summable fun n : ℕ => t ^ n / n.factorial * b n := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|t| * |B|)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left ((hb n).trans (by rw [← abs_pow]; exact le_abs_self _))
    (by positivity)

variable (R c) in
/-- The projection `g_t(y) = Σ_{z : x₀ + z = y} P_t(z)` of the walk on `ℤ` to the ring. -/
def projKernel (x₀ : Fin (m + 1)) (t : ℝ) (y : Fin (m + 1)) : ℝ :=
  Real.exp (-(totalRate R c) * t) * ∑' n : ℕ, t ^ n / n.factorial * projPow R (jumpRate c) x₀ n y

theorem hasSum_projKernel (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (x₀ y : Fin (m + 1)) (t : ℝ) :
    HasSum (fun z => liftKernel R c t z * fiberInd x₀ y z) (projKernel R c x₀ t y) := by
  have h := hasSum_liftKernel (R := R) hc0 t (fiberInd x₀ y) 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fiberInd_nonneg x₀ y z)]
    nlinarith [sq_nonneg (z : ℝ), fiberInd_le x₀ y z])
  simpa only [smul_eq_mul, projKernel, projPow] using h

theorem projKernel_zero (x₀ y : Fin (m + 1)) :
    projKernel R c x₀ 0 y = if x₀ = y then 1 else 0 := by
  unfold projKernel
  rw [mul_zero, Real.exp_zero, one_mul, tsum_eq_single 0 fun n hn => by simp [hn], projPow_zero]
  simp

theorem hasDerivAt_projKernel (hc0 : ∀ z, z ≠ 0 → 0 ≤ c z) (hcs : ∑ y ∈ window R, c y = 0)
    (x₀ y : Fin (m + 1)) (t : ℝ) :
    HasDerivAt (fun s => projKernel R c x₀ s y)
      (∑ w ∈ window R, c w * projKernel R c x₀ t (y - ringAdd (0 : Fin (m + 1)) w)) t := by
  have ha := jumpRate_nonneg hc0
  have hb : ∀ y' n, |projPow R (jumpRate c) x₀ n y'| ≤ totalRate R c ^ n := fun y' n => by
    rw [abs_of_nonneg (projPow_nonneg ha x₀ y' n)]
    exact projPow_le ha x₀ y' n
  have hS : HasDerivAt (fun s => ∑' n : ℕ, s ^ n / n.factorial * projPow R (jumpRate c) x₀ n y)
      (∑ w ∈ window R, jumpRate c w *
        ∑' n : ℕ, t ^ n / n.factorial *
          projPow R (jumpRate c) x₀ n (y - ringAdd (0 : Fin (m + 1)) w)) t := by
    refine (hasDerivAt_expSeries _ _ (hb y) t).congr_deriv ?_
    simp only [projPow_succ, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun w _ => ?_]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    · refine ((summable_expSeries _ _ (hb (y - ringAdd (0 : Fin (m + 1)) w)) t).mul_left
        (jumpRate c w)).congr
        fun n => ?_
      ring
  have hE : HasDerivAt (fun s => Real.exp (-(totalRate R c) * s))
      (Real.exp (-(totalRate R c) * t) * (-(totalRate R c) * 1)) t :=
    ((hasDerivAt_id t).const_mul _).exp
  refine (hE.mul hS).congr_deriv ?_
  rw [sum_rate_mul hcs (fun w => projKernel R c x₀ t (y - ringAdd (0 : Fin (m + 1)) w))]
  simp only [ringAdd_zero, sub_zero]
  unfold projKernel
  simp only [Finset.mul_sum]
  rw [mul_one]
  have : ∀ w ∈ window R, jumpRate c w * (Real.exp (-totalRate R c * t) *
      ∑' n : ℕ, t ^ n / n.factorial *
        projPow R (jumpRate c) x₀ n (y - ringAdd (0 : Fin (m + 1)) w)) =
      Real.exp (-totalRate R c * t) * (jumpRate c w *
        ∑' n : ℕ, t ^ n / n.factorial *
          projPow R (jumpRate c) x₀ n (y - ringAdd (0 : Fin (m + 1)) w)) :=
    fun w _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

end Projection

/-! ### The theorem -/

/-- **The walk lifted to `ℤ`** (thm:classical). -/
theorem classicalWalkLift : ClassicalWalkLift := by
  intro d L 𝓛 hd htr hpos hunit hcov hQ q hqd hqh hqt hq0 x₀ hZ R hRL hact
  obtain ⟨cr, hcr0, hcrs, hrate, ⟨K, hK, hK0, hKd, -, -⟩, -⟩ :=
    classicalWalk d L 𝓛 hd htr hpos hunit hcov hQ q hqd hqh hqt hq0 x₀ hZ
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := x₀.pos; omega⟩
  have hd0 : 0 < d := by omega
  -- the charge is the diagonal matrix of a real function
  set lamR : Fin d → ℝ := fun a => (q a a).re with hlamR
  have hqeq : q = diagonal fun a => (lamR a : ℂ) := diagonal_ofReal_conj hqd hqh
  have hlamsum : ∑ a, lamR a = 0 := by
    have h := hqt
    rw [hqeq, trace_diagonal] at h
    exact_mod_cast h
  have hlam0 : lamR ≠ 0 := by
    intro h
    apply hq0
    rw [hqeq, h]
    ext i j
    simp [diagonal_apply]
  clear_value lamR
  subst hqeq
  have hlamtr : trace (diagonal fun a => (lamR a : ℂ)) = 0 := by
    rw [trace_diagonal]
    exact_mod_cast hlamsum
  have hchi : (chiD lamR : ℂ) ≠ 0 := by
    have : 0 < chiD lamR := by
      unfold chiD
      obtain ⟨a, ha⟩ : ∃ a, lamR a ≠ 0 := by
        by_contra h
        push Not at h
        exact hlam0 (funext h)
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
      refine div_pos ?_ hd'
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (f := fun a => lamR a ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a))
    exact_mod_cast this.ne'
  have hinj : Set.InjOn (ringAdd (0 : Fin (m + 1))) (window R : Set ℤ) := ringAdd_injOn hRL
  -- the ring rates vanish off the window
  have hsupp : ∀ w : Fin (m + 1), w ∉ (window R).image (ringAdd (0 : Fin (m + 1))) → cr w = 0 := by
    intro w hw
    have hj : x₀ + w ∉ {j | ∃ z : ℤ, |z| ≤ (R : ℤ) ∧ ringAdd x₀ z = j} := fun h =>
      hw (mem_image_of_mem_window x₀ w h)
    have h0 := ntrace_siteOp_diagonal_mul hd0 hact hj (fun a => (lamR a : ℂ))
      (by exact_mod_cast hlamsum)
    rw [hrate _ hlamtr x₀, Matrix.mul_sum, ntrace_sum] at h0
    simp only [Matrix.mul_smul, ntrace_smul, siteOp_diagonal, ntrace_qd_mul_qd lamR hlamsum,
      add_right_inj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
    have := (mul_eq_zero.1 h0).resolve_right hchi
    exact_mod_cast this
  -- the lifted rates
  set c : ℤ → ℝ := fun z => if |z| ≤ (R : ℤ) then cr (ringAdd (0 : Fin (m + 1)) z) else 0
    with hc
  have hcW : ∀ z ∈ window R, c z = cr (ringAdd (0 : Fin (m + 1)) z) := fun z hz => by
    simp only [hc, abs_le.2 (Finset.mem_Icc.1 hz), ↓reduceIte]
  have hcR : ∀ z : ℤ, (R : ℤ) < |z| → c z = 0 := fun z hz => by
    simp only [hc, not_le.2 hz, ↓reduceIte]
  have hc0 : ∀ z : ℤ, z ≠ 0 → 0 ≤ c z := by
    intro z hz
    by_cases hzR : |z| ≤ (R : ℤ)
    · have hzW : z ∈ window R := Finset.mem_Icc.2 (abs_le.1 hzR)
      rw [hcW z hzW]
      refine hcr0 _ fun h => hz ?_
      have h' : ringAdd (0 : Fin (m + 1)) z = ringAdd (0 : Fin (m + 1)) 0 := by
        rw [ringAdd_zero]
        exact Fin.ext h
      exact hinj (Finset.mem_coe.2 hzW) (Finset.mem_coe.2 zero_mem_window) h'
    · rw [hcR z (not_le.1 hzR)]
  have hreindex : ∀ {M : Type} [AddCommMonoid M] (F : Fin (m + 1) → M),
      (∀ v, cr v = 0 → F v = 0) →
        ∑ w ∈ window R, F (ringAdd (0 : Fin (m + 1)) w) = ∑ v, F v := by
    intro M _ F hF
    rw [← Finset.sum_image hinj]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hF v (hsupp v hv)
  have hcs : ∑ z ∈ window R, c z = 0 := by
    rw [Finset.sum_congr rfl hcW, hreindex cr fun v h => h]
    exact hcrs
  refine ⟨c, hcR, hc0, hcs, ?_, liftKernel R c, fun z => ?_, hasDerivAt_liftKernel hc0 hcs,
    fun t ht => ⟨liftKernel_nonneg hc0 ht, hasSum_liftKernel_one hc0 t⟩, ?_,
    fun t _ => ⟨hasSum_liftKernel_mean hc0 t, hasSum_liftKernel_var hc0 t⟩,
    fun hpos f hf hM => liftKernel_clt hc0 hcR hcs hpos f hf hM⟩
  · -- the rates in terms of integer displacements
    intro q' hq' x
    rw [hrate q' hq' x, ← hreindex (fun v => (cr v : ℂ) • siteOp (x + v) q')
      (fun v h => by rw [h, Complex.ofReal_zero, zero_smul])]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hcW z hz, ringAdd_eq_add x z]
  · rw [liftKernel_zero]
    rfl
  · -- the projection to the ring is the ring walk
    intro t y
    have hode : (fun s y => projKernel R c x₀ s y) = (fun s y => K s (y - x₀)) := by
      refine ODE_solution_unique_univ (v := fun _ => walkGen cr) (s := fun _ => Set.univ)
        (K := ‖walkGen cr‖₊) (t₀ := 0) (fun _ => (walkGen cr).lipschitzWith.lipschitzOnWith)
        (fun s => ⟨?_, trivial⟩) (fun s => ⟨?_, trivial⟩) ?_
      · rw [hasDerivAt_pi]
        intro y
        refine (hasDerivAt_projKernel hc0 hcs x₀ y s).congr_deriv ?_
        rw [walkGen_apply, ← hreindex (fun v => cr v * projKernel R c x₀ s (y - v))
          (fun v h => by rw [h, zero_mul])]
        exact Finset.sum_congr rfl fun w hw => by rw [hcW w hw]
      · rw [hasDerivAt_pi]
        intro y
        refine (hKd s (y - x₀)).congr_deriv ?_
        rw [walkGen_apply]
        exact Finset.sum_congr rfl fun v _ => by rw [sub_right_comm]
      · funext y
        simp only [projKernel_zero, hK0]
        by_cases h : x₀ = y
        · subst h
          simp
        · have h' : ¬ ((y - x₀ : Fin (m + 1)) : ℕ) = 0 := by
            rw [Fin.val_eq_zero_iff, sub_eq_zero]
            exact Ne.symm h
          simp only [h, h', ↓reduceIte]
    have hs := hasSum_projKernel (R := R) hc0 x₀ y t
    rw [show projKernel R c x₀ t y = K t (y - x₀) from congrFun (congrFun hode t) y] at hs
    have hK' := hK t (y - x₀)
    rw [add_sub_cancel] at hK'
    rw [hK']
    have := Complex.ofRealCLM.hasSum hs
    convert this using 1
    · funext z
      simp only [Complex.ofRealCLM_apply, fiberInd]
      split_ifs <;> simp
    · rw [Complex.ofRealCLM_apply]

end

end Kpz.Noise
