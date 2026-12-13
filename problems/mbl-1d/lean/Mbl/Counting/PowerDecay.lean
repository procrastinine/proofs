module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Power decay from two coupled estimates on dyadic scales

The frequency weight b is estimated by its decrease and by a small
multiple of h divided by time. The growth bound for h gives a second
recursion for that quotient. A suitable positive linear combination
contracts strictly, including the error of order inverse time.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerDecay

open Real Finset

private theorem scalar {A C D E F ε α β r x y z x' y' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : r ≤ 1/4) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : x' ≤ A/2*x + D/2*y + E/2*z)
    (h₂ : y ≤ C*(y-y') + ε*x + F*z)
    (h₃ : r*C ≤ 1 - α*D/2) (h₄ : r*α ≤ α*(1-A/2) - ε)
    (h₅ : F + α*E/2 ≤ β/4) :
    C*y' + α*x' + β*(z/2) ≤ (1-r)*(C*y + α*x + β*z) := by
  have hb : r*β ≤ β/4 := (mul_le_mul_of_nonneg_right hr hβ.le).trans_eq (by ring)
  have hj : r*β ≤ β/2 - (F+α*E/2) := by linarith
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hα.le,mul_le_mul_of_nonneg_right h₃ hy,
    mul_le_mul_of_nonneg_right h₄ hx,mul_le_mul_of_nonneg_right hj hz]

private theorem from_prefix {G : ℕ → ℝ} {n₀ : ℕ} {r K : ℝ}
    (hg : ∀ n, 0 < G n) (hr : 0 < r)
    (hh : ∀ n, n₀ ≤ n → G (n+1) ≤ (1-r)*G n)
    (hk : 0 < K) (hs : ∀ j : ℕ, j ≤ n₀ → G j ≤ K * exp (-r*j)) :
    ∀ n : ℕ, G n ≤ K * ((2:ℝ)^n)^(-r) := by
  have he (n : ℕ) : G n ≤ K * exp (-r*n) := by
    induction n with
    | zero => exact hs 0 (Nat.zero_le _)
    | succ n ih =>
      by_cases hn : n₀ ≤ n
      · have hf : 1-r ≤ exp (-r) := by linarith [add_one_le_exp (-r)]
        refine (hh n hn).trans ((mul_le_mul_of_nonneg_right hf (hg _).le).trans
          ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_))
        rw [Nat.cast_succ, mul_add, mul_one, exp_add]
        ring
      · exact hs _ (Nat.lt_of_not_ge hn)
  refine fun n => (he n).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [rpow_def_of_pos (by positivity), log_pow, exp_le_exp]
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ r*n)]

private theorem power_bound {G : ℕ → ℝ} {n₀ : ℕ} {r : ℝ}
    (hg : ∀ n, 0 < G n) (hr : 0 < r)
    (hh : ∀ n, n₀ ≤ n → G (n+1) ≤ (1-r)*G n) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, G n ≤ K * ((2:ℝ)^n)^(-r) := by
  let K := ∑ j ∈ range (n₀+1), G j / exp (-r*j)
  have hp (j : ℕ) : 0 < G j / exp (-r*j) := div_pos (hg _) (exp_pos _)
  have hs (j : ℕ) (hj : j ≤ n₀) : G j ≤ K * exp (-r*j) :=
    (div_le_iff₀ (exp_pos _)).mp
      (single_le_sum (f := fun i => G i / exp (-r*i)) (fun i _ => (hp i).le)
        (mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
  have hk : 0 < K := sum_pos (fun j _ => hp j) (nonempty_range_iff.mpr (by simp))
  exact ⟨K,hk,from_prefix hg hr hh hk hs⟩

variable {b h : ℕ → ℝ} {A C D E F ε : ℝ} {n₀ : ℕ}

private theorem contraction (hA : A < 2) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hε : 0 ≤ ε) (hsmall : ε*D < 2-A)
    : ∃ r α β : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 < α ∧ 0 < β ∧ ∀ {b h : ℕ → ℝ} {n₀ : ℕ},
      (∀ n, 0 ≤ b n) → (∀ n, 0 ≤ h n) →
      (∀ n, n₀ ≤ n → h (n+1) ≤ A*h n + D*2^n*b n + E/2^n) →
      (∀ n, n₀ ≤ n → b n ≤ C*(b n - b (n+1)) + ε*(h n/2^n) + F/2^n) →
      let G (n : ℕ) := C*b n + α*(h n/2^n) + β*(1/2^n)
      (∀ n, 0 < G n) ∧ ∀ n, n₀ ≤ n → G (n+1) ≤ (1-r)*G n := by
  let α := 2*(1+ε)/(2-A+D)
  let β := 4*(F+α*E+1)
  let m := (2-A-ε*D)/(2-A+D)
  have hpos : 0 < 2-A+D := by linarith
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hm : 0 < m := div_pos (sub_pos.mpr hsmall) hpos
  let r := min (1/4) (min (m/C) (m/α))
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ 1/4 := min_le_left _ _
  have hm₁ : r*C ≤ 1-α*D/2 := by
    refine ((le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    unfold m α
    field_simp
    ring
  have hm₂ : r*α ≤ α*(1-A/2)-ε := by
    refine ((le_div_iff₀ hα).mp ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    unfold m α
    field_simp
    ring
  have hm₃ : F+α*E/2 ≤ β/4 := by unfold β; nlinarith
  refine ⟨r,α,β,hr,hs,hα,hβ,?_⟩
  intro b h n₀ hb hh hg hd
  let x (n : ℕ) := h n/2^n
  let z (n : ℕ) := (1:ℝ)/2^n
  let G (n : ℕ) := C*b n + α*x n + β*z n
  have hx (n : ℕ) : 0 ≤ x n := div_nonneg (hh n) (by positivity)
  have hz (n : ℕ) : 0 < z n := by unfold z; positivity
  have hG (n : ℕ) : 0 < G n := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hC.le (hb n)) (mul_nonneg hα.le (hx n)))
    (mul_pos hβ (hz n))
  have hc (n : ℕ) (hn : n₀ ≤ n) : G (n+1) ≤ (1-r)*G n := by
    have hu : x (n+1) ≤ A/2 * x n + D/2 * b n + E/2 * z n := by
      have he : E/2^n ≤ E := div_le_self hE (one_le_pow₀ (by norm_num))
      have hl := (hg n hn).trans (add_le_add le_rfl he)
      unfold x z
      refine (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)^(n+1))).trans_eq ?_
      rw [pow_succ]
      field_simp
    have hd' : b n ≤ C*(b n - b (n+1)) + ε*x n + F*z n := by
      rw [show F*z n = F/2^n by unfold z; ring]
      exact hd n hn
    have hstep := scalar hα hβ hs (hx n) (hb n) (hz n).le hu hd' hm₁ hm₂ hm₃
    have hz' : z (n+1) = z n / 2 := by unfold z; rw [pow_succ, div_div]
    unfold G
    rw [hz']
    exact hstep
  exact ⟨hG,hc⟩

/-- The two estimates may start at any fixed scale. At earlier scales
the prefactor absorbs the finitely many data. The strict inequality
εD < 2−A allows an arbitrary fixed growth coefficient D. -/
theorem coupled (hA : A < 2) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hε : 0 ≤ ε) (hsmall : ε*D < 2-A)
    (hb : ∀ n, 0 ≤ b n) (hh : ∀ n, 0 ≤ h n)
    (hg : ∀ n, n₀ ≤ n → h (n+1) ≤ A*h n + D*2^n*b n + E/2^n)
    (hd : ∀ n, n₀ ≤ n → b n ≤ C*(b n - b (n+1)) + ε*(h n/2^n) + F/2^n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, b n + h n/2^n ≤ K * ((2:ℝ)^n)^(-c) := by
  obtain ⟨r,α,β,hr,hs,hα,hβ,hc'⟩ := contraction hA hC hD hE hF hε hsmall
  obtain ⟨hG,hc⟩ := hc' hb hh hg hd
  have hx (n : ℕ) : 0 ≤ h n/2^n := div_nonneg (hh n) (by positivity)
  have hz (n : ℕ) : 0 < (1:ℝ)/2^n := by positivity
  obtain ⟨K,hK,hbound⟩ := power_bound hG hr hc
  have hw : 0 < min C α := lt_min hC hα
  refine ⟨r,hr,hs,K/(min C α),div_pos hK hw,fun n => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm, mul_add]
  refine le_trans ?_ (hbound n)
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hb n))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hx n)))
    (le_add_of_nonneg_right (mul_nonneg hβ.le (hz n).le))

/-- When the first inequality bounds the increase in h, it suffices
to have εD < 1. Neither sequence need be monotone. -/
theorem power (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hε : 0 ≤ ε) (hsmall : ε*D < 1)
    (hb : ∀ n, 0 ≤ b n) (hh : ∀ n, 0 ≤ h n)
    (hg : ∀ n, n₀ ≤ n → h (n+1) ≤ h n + D*2^n*b n + E/2^n)
    (hd : ∀ n, n₀ ≤ n → b n ≤ C*(b n - b (n+1)) + ε*(h n/2^n) + F/2^n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, b n + h n/2^n ≤ K * ((2:ℝ)^n)^(-c) :=
  coupled (by norm_num : (1:ℝ) < 2) hC hD hE hF hε (by linarith)
    hb hh (fun n hn => by rw [one_mul]; exact hg n hn) hd

/-- A weaker growth bound with coefficient three halves still gives
power decay provided the coupling is correspondingly smaller. -/
theorem three_halves (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hε : 0 ≤ ε) (hsmall : ε*D < 1/2)
    (hb : ∀ n, 0 ≤ b n) (hh : ∀ n, 0 ≤ h n)
    (hg : ∀ n, n₀ ≤ n → h (n+1) ≤ 3/2*h n + D*2^n*b n + E/2^n)
    (hd : ∀ n, n₀ ≤ n → b n ≤ C*(b n - b (n+1)) + ε*(h n/2^n) + F/2^n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, b n + h n/2^n ≤ K * ((2:ℝ)^n)^(-c) :=
  coupled (by norm_num) hC hD hE hF hε (by linarith) hb hh hg hd

/-- Uniformity over any family of sequences. It suffices to control
the second sequence at the starting scale, even if no uniform bound
for it is available on the preceding scales. -/
theorem uniform (hA : A < 2) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) (hsmall : ε*D < 2-A) (n₀ : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧ ∀ b h : ℕ → ℝ,
      (∀ n, b n ∈ Set.Icc (0:ℝ) 1) → (∀ n, 0 ≤ h n) → h n₀/2^n₀ ≤ H →
      (∀ n, n₀ ≤ n → h (n+1) ≤ A*h n + D*2^n*b n + E/2^n) →
      (∀ n, n₀ ≤ n → b n ≤ C*(b n - b (n+1)) + ε*(h n/2^n) + F/2^n) →
      ∀ n : ℕ, b n ≤ K * ((2:ℝ)^n)^(-c) := by
  obtain ⟨r,α,β,hr,hs,hα,hβ,hc'⟩ := contraction hA hC hD hE hF hε hsmall
  let M := C+α*H+β
  let K := M * exp (r*n₀)
  have hM : 0 < M := by unfold M; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨r,hr,hs,K/C,div_pos hk hC,fun b h hb hh hstart hg hd n => ?_⟩
  obtain ⟨hG,hc⟩ := hc' (fun j => (hb j).1) hh hg hd
  let G (j : ℕ) := if n₀ ≤ j then C*b j + α*(h j/2^j) + β*(1/2^j) else C
  have hpos (j : ℕ) : 0 < G j := by
    unfold G
    split
    · exact hG j
    · exact hC
  have hstep (j : ℕ) (hj : n₀ ≤ j) : G (j+1) ≤ (1-r)*G j := by
    simp only [G, ite_eq_left hj, ite_eq_left (Nat.le_succ_of_le hj)]
    exact hc j hj
  have hprefix (j : ℕ) (hj : j ≤ n₀) : G j ≤ K * exp (-r*j) := by
    have hu : M ≤ K * exp (-r*j) := by
      unfold K
      rw [mul_assoc, ← exp_add]
      refine le_mul_of_one_le_right hM.le (one_le_exp ?_)
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact mul_nonneg hr.le (sub_nonneg.mpr (by exact_mod_cast hj))
    refine le_trans ?_ hu
    unfold G M
    split
    next he =>
      have : j = n₀ := le_antisymm hj he
      subst j
      exact add_le_add (add_le_add (mul_le_of_le_one_right hC.le (hb _).2)
        (mul_le_mul_of_nonneg_left hstart hα.le))
        (mul_le_of_le_one_right hβ.le (div_le_self zero_le_one (one_le_pow₀ (by norm_num))))
    next => exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hβ.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hC, mul_comm]
  refine le_trans ?_ (from_prefix hpos hr hstep hk hprefix n)
  unfold G
  split
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hα.le (div_nonneg (hh _) (by positivity)))) (le_add_of_nonneg_right (by positivity))
  · exact mul_le_of_le_one_right hC.le (hb n).2

end Mbl.Counting.PowerDecay
