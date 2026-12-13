module

public import Mbl.Counting.PowerIntegrated
public import Mbl.Counting.PowerCosts

/-!
# Scaling the two-cut comparison

At fixed distance multiple A and phase parameter κ, exponentially small
finite-volume errors can be compared with inverse powers of the short
averaging time u. The required starting scale may depend on A and κ.
The coefficient of the feedback into the budget is uniform in both.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Real

variable {K Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω] {μ : Measure Ω}
    {C d κ A u s b B Δ : ℝ}

/-- Coefficient independent of the phase and distance parameters. -/
def feedback (C d : ℝ) := (3*C^4+3*C^3+2*C+2*C^2)/d

/-- Coefficient allowed to grow for small phase or large distance. -/
def multiple (C d κ A : ℝ) := 2*C^2*A/(d*κ) + 1 + 1/d

namespace Test

variable {T : Test K Ω}

/-- The scale estimates needed at a single averaging time. Only the
spatial error and the finite approximation of b need inverse-time accuracy.
The extra term in each temporal bound absorbs small truncation errors. -/
structure Bounds (T : Test K Ω) (μ : Measure Ω) (C d κ A u s b B Δ : ℝ) : Prop
    extends T.Finite μ where
  phase : T.h = κ / √s
  overlap : d*s ≤ |tracePair T.J (coords (star T.U) T.M - T.M)|
  volume : √(hsSq T.J) ≤ C * √s
  fourthM : √(hsSq (T.M^2)) ≤ C*s
  fourthL : √(hsSq (T.L^2)) ≤ C*s
  approximation : b ≤ (∫ a, hsSq (T.F a) ∂μ) + 1/u
  size_bound : weighted μ T.F ≤ C * √B
  current_bound : weighted μ T.current ≤ C * √s * √B
  shifted_bound : weighted μ T.shifted ≤ C * √s * √B
  temporalF : weighted μ T.timeF ≤ C*A*√Δ + κ^2*√B
  temporalG : weighted μ T.timeG ≤ C*A*√Δ + κ^2*√B
  angular : weighted μ T.angle ≤ C*κ*(1/√A)*√B
  separated : (∫ a, T.spatial a ∂μ) ≤ κ*√s/u

theorem Bounds.remainder_le (h : T.Bounds μ C d κ A u s b B Δ) (hs : 0 < s) :
    T.remainder ≤ 3*C*κ^2 := by
  have hcs := (sqrt_nonneg _).trans h.fourthM
  have hi := mul_le_mul h.fourthM h.fourthL (sqrt_nonneg _) hcs
  rw [← sq] at hi
  have hj := sqrt_le_sqrt hi
  rw [sqrt_sq hcs] at hj
  have ht : taylorCost T.M T.L ≤ 3*C*s := by
    unfold taylorCost
    linarith only [h.fourthM,hj]
  rw [remainder,h.phase]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  rw [div_pow,sq_sqrt hs.le]
  field_simp

theorem Bounds.main_le (h : T.Bounds μ C d κ A u s b B Δ)
    (hC : 0 ≤ C) (hk : 0 < κ) (hs : 0 < s) :
    d*κ*√s ≤ T.main + C*√s*(3*C*κ^2) := by
  have ht := mul_le_mul_of_nonneg_left h.overlap (abs_nonneg T.h)
  have hv := mul_le_mul h.volume (h.remainder_le hs)
    (show 0 ≤ T.remainder by unfold remainder taylorCost; positivity) (by positivity)
  have hr : |T.h| *(d*s) = d*κ*√s := by
    rw [h.phase,abs_of_pos (by positivity)]
    field_simp
    rw [sq_sqrt hs.le,mul_comm]
  rw [main,signal,← show T.remainder = T.h^2*taylorCost T.M T.L from rfl,← hr]
  linarith only [ht,hv]

omit [DecidableEq K] in
private lemma wt_nonneg (μ : Measure Ω) (F : Ω → Matrix K K ℂ) :
    0 ≤ weighted μ F := sqrt_nonneg _

/-- The weighted comparison after inserting the scale estimates,
before division by the current signal. -/
theorem Bounds.estimate [Nonempty K] (h : T.Bounds μ C d κ A u s b B Δ)
    (hC : 0 ≤ C) (hd : 0 < d) (hk : 0 < κ) (hA : 0 < A)
    (hs : 0 < s) (hB : 0 ≤ B) :
    d*κ*√s*b ≤
      (3*C^4+3*C^3+2*C+2*C^2) * (κ + 1/√A) * B * κ*√s +
      2*C^2*A * √(B*Δ) * √s + (1+d)*κ*√s/u := by
  let f := ∫ a, hsSq (T.F a) ∂μ
  have hf : 0 ≤ f := integral_nonneg fun _ => hsSq_nonneg _
  have hf' : f ≤ (C*√B)^2 := by
    have hv := pow_le_pow_left₀ (wt_nonneg _ _) h.size_bound 2
    change (√f)^2 ≤ _ at hv
    rwa [sq_sqrt hf] at hv
  have h1 := mul_le_mul h.temporalG h.current_bound (wt_nonneg _ _) (by positivity)
  have h2 := mul_le_mul h.temporalF h.shifted_bound (wt_nonneg _ _) (by positivity)
  have h3 := mul_le_mul h.angular h.current_bound (wt_nonneg _ _) (by positivity)
  have h4 := mul_le_mul (h.remainder_le hs)
    (mul_le_mul h.size_bound h.current_bound (wt_nonneg _ _) (by positivity))
    (mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (h.main_le hC hk hs) hf
  have h6 := mul_le_mul_of_nonneg_left hf' (show 0 ≤ C*√s*(3*C*κ^2) by positivity)
  have h7 := mul_le_mul_of_nonneg_left h.approximation
    (show 0 ≤ d*κ*√s by positivity)
  have h8 := T.integrated h.toFinite
  have h9 := h.separated
  have hh : d*κ*√s*b ≤
      κ*√s/u + (C*A*√Δ + κ^2*√B)*(C*√s*√B) +
        (C*A*√Δ + κ^2*√B)*(C*√s*√B) + 2*(C*κ*(1/√A)*√B*(C*√s*√B)) +
        3*C*κ^2*(C*√B*(C*√s*√B)) + C*√s*(3*C*κ^2)*(C*√B)^2 + d*κ*√s*(1/u) := by
    unfold f at h5 h6
    linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have hl : (3*C^4+3*C^3+2*C)*κ + 2*C^2*(1/√A) ≤
      (3*C^4+3*C^3+2*C+2*C^2)*(κ+1/√A) := by
    linarith only [show 0 ≤ 2*C^2*κ by positivity,
      show 0 ≤ (3*C^4+3*C^3+2*C)*(1/√A) by positivity]
  rw [sqrt_mul hB]
  refine hh.trans ?_
  have hx := mul_le_mul_of_nonneg_right hl (show 0 ≤ B*κ*√s by positivity)
  linear_combination hx +
    ((3*C^4+3*C^3+2*C)*κ + 2*C^2*(1/√A)) * κ*√s * sq_sqrt hB

end Test

/-- The two tunable parameters occur only in the indicated coefficients. -/
theorem Test.Bounds.normalize [Nonempty K] {T : Test K Ω}
    (h : T.Bounds μ C d κ A u s b B Δ)
    (hC : 0 ≤ C) (hd : 0 < d) (hk : 0 < κ) (hA : 0 < A)
    (hu : 0 < u) (hs : 0 < s) (hB : 0 ≤ B) :
    b ≤ feedback C d * (κ + 1/√A) * B +
      multiple C d κ A * √(B*Δ) + multiple C d κ A / u := by
  have he : b ≤ feedback C d * (κ + 1/√A) * B +
      2*C^2*A/(d*κ) * √(B*Δ) + (1+1/d)/u := by
    apply (mul_le_mul_iff_right₀ (show 0 < d*κ*√s by positivity)).mp
    refine (h.estimate hC hd hk hA hs hB).trans_eq ?_
    unfold feedback
    field_simp
    ring
  unfold multiple
  refine he.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))) (div_le_div_of_nonneg_right ?_ hu.le))
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right zero_le_one) (by positivity)
  · linarith only [show 0 ≤ 2*C^2*A/(d*κ) by positivity]

open PowerCosts

/-- The matrix size, choice of test, and the scale where the estimates
start may all depend on the parameters. Uniform bounds on the current
and both phases suffice for the dyadic comparison. -/
theorem assemble {ι : Type*} {b h : ι → ℕ → ℝ} {n₀ : ℕ}
    (hC : 0 ≤ C) (hd : 0 < d)
    (hb : ∀ i n, b i n ∈ Set.Icc (0:ℝ) 1) (hh : ∀ i n, 0 ≤ h i n)
    (ht : ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ,
      ∀ i n, N ≤ n → ∃ (K : Type*) (_ : Fintype K) (_ : DecidableEq K) (_ : Nonempty K)
        (T : Test K Ω), T.Bounds μ C d κ m (2^n) (m*2^n) (b i n)
          (budget (b i) (h i) n) (b i n-b i (n+1))) :
    Comparison b h n₀ (feedback C d) := by
  intro κ hk hk' m hm
  obtain ⟨N,hN⟩ := ht κ hk hk' m hm
  have hA : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let W := multiple C d κ m
  have hw : 0 ≤ W := by unfold W multiple; positivity
  let D := W+2^N
  have hwD : W ≤ D := le_add_of_nonneg_right (by positivity)
  have hD := hw.trans hwD
  refine ⟨D,hD,fun i n _ => ?_⟩
  have hB : 0 ≤ budget (b i) (h i) n := by
    have hb' := (hb i n).1
    have hh' := hh i n
    unfold budget
    positivity
  by_cases hlate : N ≤ n
  · obtain ⟨K,fK,dK,nK,T,q⟩ := hN i n hlate
    refine (q.normalize hC hd hk hA (by positivity) (by positivity) hB).trans ?_
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwD (sqrt_nonneg _)))
      (div_le_div_of_nonneg_right hwD (by positivity))
  · have h₁ : (2:ℝ)^n ≤ D := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show n ≤ N by omega)).trans (le_add_of_nonneg_left hw)
    have h₂ : 1 ≤ D/2^n := (one_le_div (by positivity : 0 < (2:ℝ)^n)).mpr h₁
    refine (hb i n).2.trans (h₂.trans (le_add_of_nonneg_left ?_))
    unfold feedback
    positivity

end Mbl.Counting.Power
