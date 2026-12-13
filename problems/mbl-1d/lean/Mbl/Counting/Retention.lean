module

public import Mbl.Retention.Measurements
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# How much spin transfer is necessary for loss of memory?

The distribution of transfer enters only through the probability of a
bounded interval. We choose the number of adjacent blocks first, then
choose a scale where increasing this interval has little effect on the
probability. The constant obtained for the spin record is uniform in
the distribution and the time.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Retention

open Finset

variable {p : ℝ → ℝ} {D ε R M : ℝ}

/-- The finite-block estimate from the joint charge measurement. -/
def Control (D : ℝ) (p : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ (k n : ℕ) (R K B : ℝ), 0 < k → 0 < n → 0 ≤ R → 1 ≤ B →
    max 1 R ≤ K → K ≤ R + 2*B*√(n : ℝ) →
    p R ≤ (1 + n*M)/2 + D/√(k : ℝ) + 2*K/√(n : ℝ) +
      k*(p (R + 2*B*√(n : ℝ)) - p K + k/B^2)

/-- A bounded nondecreasing function cannot have a large increase at
every one of J consecutive scales. -/
private theorem scale {J : ℕ} (hJ : 0 < J) (f : ℕ → ℝ)
    (h0 : 0 ≤ f 0) (h1 : f J ≤ 1) :
    ∃ j < J, f (j+1) - f j ≤ 1 / (J : ℝ) := by
  by_contra! hf
  have h : ∑ _j ∈ range J, 1 / (J : ℝ) < ∑ j ∈ range J, (f (j+1) - f j) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne') (fun j hj => hf j (mem_range.mp hj))
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul, mul_one_div,
    div_self (show (J : ℝ) ≠ 0 by positivity)] at h
  linarith

private lemma choose_sizes (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ (k J : ℕ) (B : ℝ), 0 < k ∧ 0 < J ∧ 1 ≤ B ∧ D/√(k : ℝ) ≤ ε/8 ∧
      k*(1/(J : ℝ)) ≤ ε/8 ∧ k*((k : ℝ)/B^2) ≤ ε/8 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((D / (ε/8))^2)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (sq_nonneg _) hk)
  have hp : 0 < ε/8 := by positivity
  obtain ⟨J,hj⟩ := exists_nat_gt ((k : ℝ)/(ε/8))
  have hj0 : 0 < J := Nat.cast_pos.mp (lt_trans (by positivity) hj)
  let B := 1 + (k : ℝ) ^ 2 / (ε/8)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨k,J,B,hk0,hj0,hB,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < √(k : ℝ)), mul_comm]
    exact (div_le_iff₀ hp).mp ((Real.le_sqrt (by positivity) (by positivity)).mpr hk.le)
  · rw [mul_one_div, div_le_iff₀ (by positivity : 0 < (J : ℝ)), mul_comm]
    exact (div_le_iff₀ hp).mp hj.le
  · rw [← mul_div_assoc, ← sq, div_le_iff₀ (by positivity : 0 < B^2), mul_comm]
    apply (div_le_iff₀ hp).mp
    exact (le_add_of_nonneg_left zero_le_one).trans (show B ≤ B^2 by nlinarith)

private lemma choose_length {K : ℝ} (hK : 1 ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ K ≤ √(n : ℝ) ∧ 2*K/√(n : ℝ) ≤ ε/8 ∧
      √(n : ℝ) ≤ (32/ε+1)*K := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let m := ⌈32*K/ε⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hlo : 32*K ≤ m*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hhi : (m : ℝ) ≤ 32*K/ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨m^2, by positivity, ?_⟩
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
  refine ⟨?_,?_,?_⟩
  · nlinarith [show 0 ≤ (m:ℝ) by positivity]
  · rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    nlinarith
  · apply hhi.trans
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith


/-- Effective transfer criterion, uniform in time and system size.
For the up-spin count the threshold R is twice the net transfer
in physical units. -/
theorem linear_memory (hD : 0 ≤ D) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ → ℝ} {M R : ℝ}, 0 ≤ R → Monotone p →
      (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) → Control D p M →
      1/2 + ε ≤ p R → c / (1+R)^2 ≤ M := by
  obtain ⟨k,J,B,hk,hJ,hB,hDk,hj,hb⟩ := choose_sizes hD he
  let a := 32/ε+1
  let L := 1+2*B*a
  have ha : 0 < a := by unfold a; positivity
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨ε/(a*L^J)^2, by positivity, ?_⟩
  intro p M R hR hmono hp0 hp1 hc hp
  let x := fun j : ℕ => (1+R)*L^j
  obtain ⟨j,hjJ,hinc⟩ := scale hJ (fun j => p (x j)) (hp0 _) (hp1 _)
  let K := x j
  have hKR : 1+R ≤ K := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hK : 1 ≤ K := (le_add_of_nonneg_right hR).trans hKR
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨n,hn,hnK,hsmall,hnL⟩ := choose_length hK he he'
  have hSK : K ≤ R+2*B*√(n : ℝ) := by
    exact hnK.trans ((le_mul_of_one_le_left (by positivity) (show 1 ≤ 2*B by linarith)).trans
      (le_add_of_nonneg_left hR))
  have hSL : R+2*B*√(n : ℝ) ≤ x (j+1) := by
    calc
      _ ≤ K+2*B*(a*K) := add_le_add (by linarith) (mul_le_mul_of_nonneg_left hnL (by positivity))
      _ = x (j+1) := by unfold K x L; rw [pow_succ]; ring
  have hgap : p (R+2*B*√(n : ℝ)) - p K ≤ 1 / (J : ℝ) :=
    (sub_le_sub (hmono hSL) (le_refl (p K))).trans hinc
  have hg := (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) k)).trans hj
  have hcost := hc k n R K B hk hn hR hB (max_le hK (by linarith)) hSK
  have hgain : ε ≤ (n : ℝ)*M := by linarith only [hp, hcost, hDk, hg, hb, hsmall]
  have hmax : (n : ℝ) ≤ (a*L^J)^2 * (1+R)^2 := by
    rw [← mul_pow]
    have hroot : √(n : ℝ) ≤ (a*L^J)*(1+R) := by
      calc
        _ ≤ a*K := hnL
        _ ≤ a*((1+R)*L^J) := by
          apply mul_le_mul_of_nonneg_left _ ha.le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hjJ.le) (by positivity)
        _ = _ := by ring
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  rw [div_le_iff₀ (by positivity : 0 < (1+R)^2),
    div_le_iff₀ (by positivity : 0 < (a*L^J)^2)]
  have hM := pos_of_mul_pos_right (he.trans_le hgain) (Nat.cast_nonneg _)
  exact (hgain.trans (mul_le_mul_of_nonneg_right hmax hM.le)).trans_eq (by ring)

end Mbl.Counting.Retention
