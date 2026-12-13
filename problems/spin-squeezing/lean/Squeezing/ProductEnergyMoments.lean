module

public import Squeezing.ProductEnergy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# From even moments to exponential moments

The scalar bound $e^x \le 2\cosh x$ only uses the even powers of
the positive square root. These powers are moments of the Gram
operator, so the estimate applies without a normality hypothesis.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert Mixed Ward Velocity GraphEnergy.Thermal

variable {N : ℕ} {ρ R T : Op N} {l C M : ℝ} {ι : Type*} [Fintype ι]
  {p x : ι → ℝ}

theorem factorial_bound (hl : 0 ≤ l) (hC : 0 ≤ C) (h : 3*l*C ≤ 1) (k : ℕ) :
    l^(2*k)*(C*k)^(2*k)/((2*k).factorial:ℝ) ≤ (1/4:ℝ)^k := by
  have hf := Real.pow_div_factorial_le_exp ((2*k:ℕ):ℝ) (by positivity) (2*k)
  have he : Real.exp ((2*k:ℕ):ℝ) ≤ 3^(2*k) := by
    simpa only [←Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le (2*k)
  have hg : l*(C*k) ≤ (1/6:ℝ)*((2*k:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)]
  rw [←mul_pow]
  calc
    _ ≤ ((1/6:ℝ)*((2*k:ℕ):ℝ))^(2*k)/((2*k).factorial:ℝ) := by gcongr
    _ = (1/6:ℝ)^(2*k)*(((2*k:ℕ):ℝ)^(2*k)/((2*k).factorial:ℝ)) := by
      rw [mul_pow,mul_div_assoc]
    _ ≤ (1/6:ℝ)^(2*k)*3^(2*k) := mul_le_mul_of_nonneg_left (hf.trans he) (by positivity)
    _ = _ := by rw [←mul_pow,pow_mul]; norm_num

theorem exponential_bound (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hl : 0 ≤ l) (hC : 0 ≤ C) (h : 3*l*C ≤ 1) (hM : 1 ≤ M)
    (hm : ∀ k : ℕ, 0 < k → ∑ i, p i * x i^(2*k) ≤ M*(C*k)^(2*k)) :
    ∑ i, p i * Real.exp (l*x i) ≤ 4*M := by
  have ha : 0 ≤ M := zero_le_one.trans hM
  have hv : HasSum (fun k : ℕ => ∑ i, p i * ((l*x i)^(2*k)/((2*k).factorial:ℝ)))
      (∑ i, p i*Real.cosh (l*x i)) :=
    hasSum_sum (f:=fun i (k : ℕ) => p i * ((l*x i)^(2*k)/((2*k).factorial:ℝ)))
      (fun i _ => (Real.hasSum_cosh (l*x i)).mul_left _)
  have hg := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left M
  have hu : ∑ i, p i*Real.cosh (l*x i) ≤ M*(1-1/4:ℝ)⁻¹ := by
    refine hasSum_le (fun k => ?_) hv hg
    by_cases hk : k = 0
    · simpa only [hk,mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
        mul_one,hs] using hM
    calc
      _ = l^(2*k)*(∑ i, p i*x i^(2*k))/((2*k).factorial:ℝ) := by
        rw [Finset.mul_sum,Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow,←mul_div_assoc,mul_left_comm]
      _ ≤ l^(2*k)*(M*(C*k)^(2*k))/((2*k).factorial:ℝ) := by
        have ho := hm k (Nat.pos_of_ne_zero hk)
        gcongr
      _ = M*(l^(2*k)*(C*k)^(2*k)/((2*k).factorial:ℝ)) := by
        rw [mul_left_comm,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_bound hl hC h k) ha
  apply le_trans (b:=2*∑ i, p i*Real.cosh (l*x i))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-(l*x i))]
  norm_num at hu
  linarith only [hu,ha]

theorem power_eigen {v : Space N} {x : ℝ} (hv : R v = (x:ℂ) • v) (k : ℕ) :
    (R^k) v = ((x^k:ℝ):ℂ) • v := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,Complex.ofReal_one,one_smul]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hv,smul_smul,pow_succ,Complex.ofReal_mul]

theorem Exponential.of_moments_weighted (d : Density ρ) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (h : 3*l*C ≤ 1) (hM : 1 ≤ M)
    (hm : ∀ k : ℕ, 0 < k → mean ρ ((star T*T)^k) ≤ M*(C*k)^(2*k)) :
    Exponential ρ T l (4*M) := by
  obtain ⟨R,hR⟩ := Absolute.exists_absolute T
  obtain ⟨b,x,he,_⟩ := positive_basis hR.positive
  refine ⟨R,hR.positive,by rw [sq,hR.square],?_⟩
  have hh (i) : NormedSpace.exp ((l:ℂ) • R) (b i) = (Real.exp (l*x i):ℂ) • b i :=
    expo_level (he i) l
  rw [Density.mean_eigen b hh]
  apply exponential_bound (fun i => d.nonneg _) (d.trace_in b) hl hC h hM
  intro k hk
  have hf (i) : ((star T*T)^k) (b i) = ((x i^(2*k):ℝ):ℂ) • b i := by
    rw [←hR.square,←sq,←pow_mul,power_eigen (he i)]
  have hg := hm k hk
  rw [Density.mean_eigen b (e:=fun i => x i^(2*k)) hf] at hg
  exact hg

theorem Exponential.of_moments (d : Density ρ) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (h : 3*l*C ≤ 1) (hm : ∀ k : ℕ, 0 < k → mean ρ ((star T*T)^k) ≤ (C*k)^(2*k)) :
    Exponential ρ T l 4 := by
  simpa only [mul_one] using Exponential.of_moments_weighted (T:=T) d hl hC h (le_refl 1)
    (fun k hk => by rw [one_mul]; exact hm k hk)

end Squeezing.ProductEnergy
