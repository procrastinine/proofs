import Kpz.Mixture.SpinHalf

/-!
# thm:mixture (ii): the `SU(2)` mixture structure of the transfer

Let `W` be a unitary on `(ℂ²)^{⊗L}` commuting with `g^{⊗L}` for all `g ∈ SU(2)`, `A` a set of
sites and `J` the two-measurement transfer of `Q_A = Σ_{x ∈ A} σ^z_x / 2` in the trace state, with
law `twoLaw W (spinZ A)` (its characteristic function is `τ(e^{iθQ_A} W^* e^{-iθQ_A} W)`,
`Kpz.Experiment.twoLaw_cexp`).  Then (thm:mixture)

* `mixture_two`: the law of `J` is a mixture `Σ_j w_j · Unif{-j, …, j}`, `0 ≤ j ≤ |A|`;
* `transfer_pmf_even`, `transfer_pmf_antitone`: `P(J = m)` is even and non-increasing in `|m|`.

The proof is by the ladder inequality of `Kpz.Mixture.Ladder` and the spin flip, instead of the
isotypic decomposition used in the manuscript (proof of thm:mixture).  The weights are
`w_j = (2j+1)(P(J = j) - P(J = j+1))` (`mixWeight`).  The part of the argument which does not depend
on the spin is stated for any law with the ladder property (`LadderLaw`): integer transfers with
even sector weights that are non-increasing on the non-negative side.
-/
noncomputable section
open Matrix Finset MeasureTheory
namespace Kpz.Mixture
open Kpz.Lax Kpz.Experiment

/-- The uniform law on `{-j, …, j}`. -/
def uniformInt (j : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.Icc (-(j : ℤ)) j, ENNReal.ofReal (1 / (2 * j + 1)) • Measure.dirac (k : ℝ)

/-! ### Finitely supported measures on the line -/

lemma discrete_apply {α : Type*} (s : Finset α) (c : α → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (a : α → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (a i)) S =
      ENNReal.ofReal (∑ i ∈ s, c i * S.indicator (fun _ => (1 : ℝ)) (a i)) := by
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases h : a i ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · intro i hi
    exact mul_nonneg (hc i hi) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma uniformInt_apply (j : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    uniformInt j S = ENNReal.ofReal (∑ k ∈ Finset.Icc (-(j : ℤ)) j,
      1 / (2 * (j : ℝ) + 1) * S.indicator (fun _ => (1 : ℝ)) (k : ℝ)) :=
  discrete_apply _ _ (fun _ _ => by positivity) _ hS

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma twoLaw_apply (V : Matrix ι ι ℂ) (Q : ι → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    twoLaw V Q S = ENNReal.ofReal (∑ x, ∑ y, twoWeight V x y *
      S.indicator (fun _ => (1 : ℝ)) (Q x - Q y)) := by
  unfold twoLaw
  rw [discrete_apply _ _ (fun p _ => twoWeight_nonneg V p.1 p.2) _ hS, Fintype.sum_prod_type]

/-- The probability of the transfer `s` is the normalized weight of the sector `s`. -/
theorem twoLaw_singleton (V : Matrix ι ι ℂ) (Q : ι → ℝ) (s : ℝ) :
    (twoLaw V Q).real {s} = secWeight Q s V / Fintype.card ι := by
  rw [Measure.real, twoLaw_apply V Q (measurableSet_singleton s), ENNReal.toReal_ofReal]
  · unfold secWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : Q x - Q y = s
    · rw [if_pos h, Set.indicator_of_mem (Set.mem_singleton_iff.2 h), mul_one, twoWeight]
    · rw [if_neg h, Set.indicator_of_notMem (fun h' => h (Set.mem_singleton_iff.1 h')), mul_zero,
        zero_div]
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (twoWeight_nonneg V x y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Grouping a double sum by the integer value of the transfer. -/
lemma sum_by_transfer (c : ι → ι → ℝ) (N : ι → ℤ) (n : ℕ)
    (hN : ∀ x y, N x - N y ∈ Finset.Icc (-(n : ℤ)) n) (G : ℤ → ℝ) :
    ∑ x, ∑ y, c x y * G (N x - N y) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (∑ x, ∑ y, if N x - N y = k then c x y else 0) * G k := by
  have e : ∀ x y, c x y * G (N x - N y) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (if N x - N y = k then c x y else 0) * G k := by
    intro x y
    rw [Finset.sum_eq_single (N x - N y)]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (hN x y) h
  simp only [e, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

end General

/-! ### Summation by parts for even weights -/

lemma sum_Icc_symm_succ (f : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), f k =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k + f ((n : ℤ) + 1) + f (-((n : ℤ) + 1)) := by
  have h : Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1) =
      insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- An even sequence of weights on `{-n, …, n}` as a combination of the uniform weights. -/
lemma abel_symm (p G : ℤ → ℝ) (hsym : ∀ k, p (-k) = p k) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, p k * G k =
      ∑ j ∈ range (n + 1), (p j - p ((j : ℤ) + 1)) * ∑ k ∈ Finset.Icc (-(j : ℤ)) j, G k +
        p ((n : ℤ) + 1) * ∑ k ∈ Finset.Icc (-(n : ℤ)) n, G k := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rw [sum_Icc_symm_succ, sum_Icc_symm_succ, ih, hsym]
    ring

/-! ### Laws with the ladder property -/

section Ladder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The transfer of the charge `Q` under `W` takes integer values in `[-n, n]`, and its sector
weights are even and non-increasing on the non-negative side. -/
structure LadderLaw (W : Matrix ι ι ℂ) (Q : ι → ℝ) (n : ℕ) : Prop where
  int : ∃ N : ι → ℤ, (∀ x y, Q x - Q y = ((N x - N y : ℤ) : ℝ)) ∧
    ∀ x y, N x - N y ∈ Finset.Icc (-(n : ℤ)) n
  even : ∀ s : ℝ, secWeight Q (-s) W = secWeight Q s W
  step : ∀ m : ℝ, -1 < m → secWeight Q (m + 1) W ≤ secWeight Q m W

variable {W : Matrix ι ι ℂ} {Q : ι → ℝ} {n : ℕ}

theorem LadderLaw.pmf_even (h : LadderLaw W Q n) (s : ℝ) :
    (twoLaw W Q).real {-s} = (twoLaw W Q).real {s} := by
  rw [twoLaw_singleton, twoLaw_singleton, h.even]

theorem LadderLaw.pmf_step (h : LadderLaw W Q n) {m : ℝ} (hm : -1 < m) :
    (twoLaw W Q).real {m + 1} ≤ (twoLaw W Q).real {m} := by
  rw [twoLaw_singleton, twoLaw_singleton]
  exact div_le_div_of_nonneg_right (h.step m hm) (Nat.cast_nonneg _)

theorem LadderLaw.pmf_antitone (h : LadderLaw W Q n) {m k : ℤ} (hmk : |m| ≤ |k|) :
    (twoLaw W Q).real {(k : ℝ)} ≤ (twoLaw W Q).real {(m : ℝ)} := by
  have habs : ∀ k : ℤ, (twoLaw W Q).real {(k : ℝ)} =
      (twoLaw W Q).real {((k.natAbs : ℕ) : ℝ)} := by
    intro k
    rcases Int.natAbs_eq k with hk | hk
    · conv_lhs => rw [hk]
      rfl
    · conv_lhs => rw [hk]
      rw [Int.cast_neg, h.pmf_even]
      rfl
  have hnat : ∀ a b : ℕ, a ≤ b → (twoLaw W Q).real {(b : ℝ)} ≤ (twoLaw W Q).real {(a : ℝ)} := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      refine le_trans ?_ ih
      rw [Nat.cast_succ]
      exact h.pmf_step (by have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith)
  rw [habs m, habs k]
  refine hnat _ _ ?_
  rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hmk

/-- The weights of the mixture: `w_j = (2j+1)(P(J = j) - P(J = j+1))`. -/
def mixWeight (W : Matrix ι ι ℂ) (Q : ι → ℝ) (j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * ((twoLaw W Q).real {(j : ℝ)} - (twoLaw W Q).real {(j : ℝ) + 1})

lemma LadderLaw.mixWeight_nonneg (h : LadderLaw W Q n) (j : ℕ) : 0 ≤ mixWeight W Q j :=
  mul_nonneg (by positivity) (sub_nonneg.2 (h.pmf_step
    (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)))

/-- Expectations under the law of the transfer are combinations of uniform averages. -/
theorem LadderLaw.mixture_sum (h : LadderLaw W Q n) (g : ℝ → ℝ) :
    ∑ x, ∑ y, twoWeight W x y * g (Q x - Q y) =
      ∑ j ∈ range (n + 1), mixWeight W Q j *
          ∑ k ∈ Finset.Icc (-(j : ℤ)) j, 1 / (2 * (j : ℝ) + 1) * g (k : ℝ) := by
  obtain ⟨N, hQN, hN⟩ := h.int
  set p : ℤ → ℝ := fun k => (twoLaw W Q).real {(k : ℝ)} with hp
  have hpk : ∀ k : ℤ, (∑ x, ∑ y, if N x - N y = k then twoWeight W x y else 0) = p k := by
    intro k
    rw [hp]
    simp only
    rw [twoLaw_singleton, secWeight, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : (Q x - Q y = (k : ℝ)) ↔ (N x - N y = k) := by
      rw [hQN]; exact Int.cast_inj
    by_cases h' : N x - N y = k
    · rw [if_pos h', if_pos (e.2 h'), twoWeight]
    · rw [if_neg h', if_neg (fun h'' => h' (e.1 h'')), zero_div]
  have hsym : ∀ k, p (-k) = p k := by
    intro k
    rw [hp]
    simp only
    rw [Int.cast_neg, h.pmf_even]
  have hzero : p ((n : ℤ) + 1) = 0 := by
    rw [← hpk]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    have := Finset.mem_Icc.1 (hN x y)
    rw [if_neg (by omega)]
  have h1 := sum_by_transfer (fun x y => twoWeight W x y) N n hN (fun k => g (k : ℝ))
  simp only [hpk] at h1
  have h2 : ∀ x y : ι, twoWeight W x y * g (Q x - Q y) =
      twoWeight W x y * g ((N x - N y : ℤ) : ℝ) := fun x y => by rw [hQN]
  simp only [h2]
  rw [h1, abel_symm p _ hsym, hzero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mixWeight]
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  simp only [hp]
  push_cast
  field_simp

lemma card_Icc_symm (j : ℕ) :
    ∑ _k ∈ Finset.Icc (-(j : ℤ)) j, 1 / (2 * (j : ℝ) + 1) * (1 : ℝ) = 1 := by
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have e : ((j : ℤ) + 1 - -(j : ℤ)).toNat = 2 * j + 1 := by omega
  rw [e]
  push_cast
  field_simp

theorem LadderLaw.mixWeight_sum (h : LadderLaw W Q n) (hWu : Wᴴ * W = 1) :
    ∑ j ∈ range (n + 1), mixWeight W Q j = 1 := by
  have h1 := h.mixture_sum (fun _ => (1 : ℝ))
  have hone : ∑ x, ∑ y, twoWeight W x y * (1 : ℝ) = 1 := by
    simp only [mul_one, twoWeight_col hWu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [hone] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_Icc_symm, mul_one]

/-- A law with the ladder property is a mixture of the uniform laws on `{-j, …, j}`. -/
theorem LadderLaw.mixture (h : LadderLaw W Q n) :
    twoLaw W Q = ∑ j ∈ range (n + 1), ENNReal.ofReal (mixWeight W Q j) • uniformInt j := by
  refine Measure.ext fun S hS => ?_
  rw [twoLaw_apply W _ hS, Measure.finsetSum_apply,
    h.mixture_sum (S.indicator fun _ => (1 : ℝ)), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.smul_apply, uniformInt_apply j hS, smul_eq_mul,
      ← ENNReal.ofReal_mul (h.mixWeight_nonneg j)]
  · intro j _
    refine mul_nonneg (h.mixWeight_nonneg j)
      (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Ladder

/-! ### Qubits -/

variable {L : ℕ}

/-- The number of sites of `A` in the state `0` (spin up). -/
def upCount (A : Finset (Fin L)) (σ : Cfg 2 L) : ℤ := ∑ i ∈ A, if σ i = 0 then 1 else 0

lemma spinZ_eq_upCount (A : Finset (Fin L)) (σ : Cfg 2 L) :
    spinZ A σ = (upCount A σ : ℝ) - (A.card : ℝ) / 2 := by
  unfold spinZ upCount
  rw [Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold halfSpin
  split_ifs <;> norm_num

lemma upCount_mem (A : Finset (Fin L)) (σ : Cfg 2 L) : 0 ≤ upCount A σ ∧ upCount A σ ≤ A.card := by
  unfold upCount
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  · calc ∑ i ∈ A, (if σ i = 0 then (1 : ℤ) else 0) ≤ ∑ _i ∈ A, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = A.card := by simp

lemma spinZ_sub (A : Finset (Fin L)) (x y : Cfg 2 L) :
    spinZ A x - spinZ A y = ((upCount A x - upCount A y : ℤ) : ℝ) := by
  rw [spinZ_eq_upCount, spinZ_eq_upCount]; push_cast; ring

section Main
variable {W : Matrix (Cfg 2 L) (Cfg 2 L) ℂ}

/-- The transfer of `Q_A` under an `SU(2)`-invariant evolution has the ladder property. -/
theorem ladderLaw_spin (hW : SU2Invariant W) (A : Finset (Fin L)) :
    LadderLaw W (spinZ A) A.card where
  int := ⟨upCount A, spinZ_sub A, fun x y => by
    have hx := upCount_mem A x
    have hy := upCount_mem A y
    rw [Finset.mem_Icc]
    constructor <;> omega⟩
  even := secWeight_spin_neg hW A
  step := fun _ hm => secWeight_spin_step hW A hm

/-- **thm:mixture (ii), evenness**: `P(J = -s) = P(J = s)`. -/
theorem transfer_pmf_even (hW : SU2Invariant W) (A : Finset (Fin L)) (s : ℝ) :
    (twoLaw W (spinZ A)).real {-s} = (twoLaw W (spinZ A)).real {s} :=
  (ladderLaw_spin hW A).pmf_even s

/-- `P(J = m + 1) ≤ P(J = m)` for `m > -1`. -/
theorem transfer_pmf_step (hW : SU2Invariant W) (A : Finset (Fin L)) {m : ℝ} (hm : -1 < m) :
    (twoLaw W (spinZ A)).real {m + 1} ≤ (twoLaw W (spinZ A)).real {m} :=
  (ladderLaw_spin hW A).pmf_step hm

/-- **thm:mixture (ii), monotonicity**: `P(J = m)` is non-increasing in `|m|`. -/
theorem transfer_pmf_antitone (hW : SU2Invariant W) (A : Finset (Fin L)) {m n : ℤ}
    (h : |m| ≤ |n|) :
    (twoLaw W (spinZ A)).real {(n : ℝ)} ≤ (twoLaw W (spinZ A)).real {(m : ℝ)} :=
  (ladderLaw_spin hW A).pmf_antitone h

/-- **thm:mixture (ii)**.  Let `W` be a unitary on `(ℂ²)^{⊗L}` commuting with `g^{⊗L}`
for all `g ∈ SU(2)` and `A` a set of sites.  The two-measurement transfer `J` of
`Q_A = Σ_{x ∈ A} σ^z_x / 2` in the trace state is a mixture of the uniform laws on `{-j, …, j}`,
`0 ≤ j ≤ |A|`. -/
theorem mixture_two (hWu : Wᴴ * W = 1) (hW : SU2Invariant W) (A : Finset (Fin L)) :
    ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j ∈ range (A.card + 1), w j = 1 ∧
      twoLaw W (spinZ A) = ∑ j ∈ range (A.card + 1), ENNReal.ofReal (w j) • uniformInt j :=
  ⟨mixWeight W (spinZ A), (ladderLaw_spin hW A).mixWeight_nonneg,
    (ladderLaw_spin hW A).mixWeight_sum hWu, (ladderLaw_spin hW A).mixture⟩

end Main

end Kpz.Mixture
