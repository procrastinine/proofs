module

public import Mbl.Jacobi.Moments
public import Mbl.Jacobi.Propagation
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Algebra.Pi

/-!
# Resolvent data at the eigenvalues of a Jacobi matrix

The constant coefficient of the regularized resolvent is the spectral
projection and the next coefficient is the reduced resolvent. Keeping just
these two terms, with a formal variable whose square is zero, suffices
for every identity in the recovery argument.
-/

@[expose] public section
noncomputable section

open Finset TrivSqZeroExt

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} (S : Modes A)

/-- Regular part of the resolvent at the eigenvalue indexed by a. -/
def reduced (a : Fin n) (i j : ℕ) :=
  ∑ b ∈ univ.erase a, S.u b i * S.u b j / (S.e a - S.e b)

lemma reduced_symm (a : Fin n) (i j : ℕ) : S.reduced a i j = S.reduced a j i := by
  unfold reduced
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

lemma reduced_row (hs : Function.Injective S.e) (a : Fin n) (i j : ℕ)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    (S.e a - A.v i) * S.reduced a i j + S.u a i * S.u a j =
      A.t (i - 1) * S.reduced a (i - 1) j + A.t i * S.reduced a (i + 1) j +
        if i = j then 1 else 0 := by
  have hh :
      (S.e a - A.v i) * S.reduced a i j -
        A.t (i - 1) * S.reduced a (i - 1) j - A.t i * S.reduced a (i + 1) j =
        ∑ b ∈ univ.erase a, S.u b i * S.u b j := by
    simp only [reduced, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hne := sub_ne_zero.mpr (hs.ne (mem_erase.mp hb).1.symm)
    field_simp
    linear_combination S.u b j * S.eigen b i hi hin
  have h := S.complete i j hi hin
  rw [← add_sum_erase _ _ (mem_univ a)] at h
  linarith

/-- The regularized resolvent at all eigenvalues simultaneously, modulo
the square of the formal increment. -/
def green (hs : Function.Injective S.e) : Green A (Fin n → DualNumber ℝ) where
  z a := (S.e a, 1)
  ε _ := DualNumber.eps
  g i j a := (S.u a i * S.u a j, S.reduced a i j)
  symm i j := by
    funext a
    rw [mul_comm, S.reduced_symm]
  row i j hi hin := by
    funext a
    simp only [Pi.add_apply, ite_apply, Pi.zero_apply]
    apply TrivSqZeroExt.ext
    · simp only [fst_add, apply_ite TrivSqZeroExt.fst, DualNumber.fst_eps, fst_zero, ite_self, add_zero]
      change (S.e a - A.v i) * (S.u a i * S.u a j) =
        A.t (i - 1) * (S.u a (i - 1) * S.u a j) + A.t i * (S.u a (i + 1) * S.u a j)
      linear_combination S.u a j * S.eigen a i hi hin
    · simp only [snd_add, apply_ite TrivSqZeroExt.snd, DualNumber.snd_eps, snd_zero]
      change (S.e a - A.v i) * S.reduced a i j + (1 - 0) * (S.u a i * S.u a j) =
        (A.t (i - 1) * S.reduced a (i - 1) j + 0 * (S.u a (i - 1) * S.u a j)) +
        (A.t i * S.reduced a (i + 1) j + 0 * (S.u a (i + 1) * S.u a j)) + _
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact S.reduced_row hs a i j hi hin

/-- Weight the coefficients of the formal increment by d. -/
def residue (d : Fin n → ℝ) : (Fin n → DualNumber ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, d a * TrivSqZeroExt.snd (f a)
  map_add' f g := by simp only [Pi.add_apply, snd_add, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, snd_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (d : Fin n → ℝ)

/-- The first-order response to changing the diagonal at site i. -/
def gradient (i : ℕ) := ∑ a, d a * S.u a i ^ 2

/-- The mixed second response at sites i and j. -/
def hessian (i j : ℕ) :=
  ∑ a, d a * (2 * S.u a i * S.u a j * S.reduced a i j)

lemma gradient_eq (i : ℕ) : S.gradient d i = S.entry d i i := by
  simp [gradient, entry, sq, mul_assoc]

lemma hessian_symm (i j : ℕ) : S.hessian d i j = S.hessian d j i := by
  unfold hessian
  refine sum_congr rfl fun a _ => ?_
  rw [S.reduced_symm a i j]
  ring

lemma hessian_outside {i : ℕ} (hi : i = 0 ∨ n < i) (j : ℕ) : S.hessian d i j = 0 := by
  simp [hessian, S.outside _ i hi]

lemma D_eq (hs : Function.Injective S.e) (i j : ℕ) :
    (S.green hs).D (residue d) i j = S.entry d i j := by
  change ∑ a, d a * (0 * S.reduced a i j + 1 * (S.u a i * S.u a j)) = S.entry d i j
  simp [entry, mul_assoc]

lemma Y_eq (hs : Function.Injective S.e) (i j : ℕ) :
    (S.green hs).Y (residue d) i j = S.hessian d i j := by
  rw [Green.Y, sq]
  change ∑ a, d a * (S.u a i * S.u a j * S.reduced a i j +
    S.reduced a i j * (S.u a i * S.u a j)) = _
  unfold hessian
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- A uniform bound on the two responses in the physical volume. -/
def SmallJet (B : ℝ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → |S.gradient d i| ≤ B) ∧
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → |S.hessian d i j| ≤ B)

variable {M ω B : ℝ}

lemma hessian_bound (hB : 0 ≤ B) (h : S.SmallJet d B) (i j : ℕ) :
    |S.hessian d i j| ≤ B := by
  by_cases hi : i = 0 ∨ n < i
  · rw [S.hessian_outside d hi, abs_zero]
    exact hB
  by_cases hj : j = 0 ∨ n < j
  · rw [S.hessian_symm, S.hessian_outside d hj, abs_zero]
    exact hB
  exact h.2 i j (by omega) (by omega) (by omega) (by omega)

/-- One exponential factor suffices for all three recursions. -/
def jetCost (M : ℝ) := 2 * cost M ^ 2 * stepCost M

lemma jetCost_eq (M : ℝ) : jetCost M = 2880 * M ^ 7 := by
  unfold jetCost cost stepCost
  ring

/-- Simultaneous recovery for all real spectral weights. Every single
weight times its spectral separation is controlled by first and second
responses and by one product of nested field differences. -/
theorem jet_bound (hM : Bounded A M) (hs : Function.Injective S.e)
    (hω : 0 < ω) (hω' : ω ≤ 1)
    (hpath : ∀ i, 1 ≤ i → i + 1 ≤ n → Nested A.v n i (i + 1) n ω)
    (hB : 0 ≤ B) (hsmall : S.SmallJet d B) (a : Fin n) :
    ω * |S.separation a * d a| ≤ jetCost M ^ n * B := by
  have hY (i j) : |(S.green hs).Y (residue d) i j| ≤ B := by
    rw [S.Y_eq]
    exact S.hessian_bound d hB hsmall i j
  let r := stepCost M ^ n * B / ω
  have hr : B ≤ r := by
    apply (le_div_iff₀ hω).mpr
    exact (mul_le_of_le_one_right hB hω').trans
      (le_mul_of_one_le_left hB (one_le_pow₀ (one_le_stepCost hM.one)))
  have hc : S.EntryBound d (cost M ^ n * r) := by
    apply S.propagate d hM (hB.trans hr)
    · intro i hi hin
      rw [← gradient_eq]
      exact (hsmall.1 i hi hin).trans hr
    · intro i hi hin
      rw [← S.D_eq d hs]
      exact (S.green hs).weighted_edge _ hM hB hY hi hin hω (hpath i hi hin)
  have hpos : 0 ≤ cost M ^ n := pow_nonneg (zero_le_one.trans (one_le_cost hM.one)) _
  have hiso := S.isolate d hM (mul_nonneg hpos (hB.trans hr)) hc a
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  rw [mul_comm ω, ← le_div_iff₀ hω]
  refine hiso.trans ((mul_le_mul_of_nonneg_right hn
    (mul_nonneg hpos (mul_nonneg hpos (hB.trans hr)))).trans_eq ?_)
  unfold r jetCost
  rw [mul_pow, mul_pow, pow_right_comm (cost M) 2 n]
  ring

/-- A nonzero weight with sufficiently large spectral separation forces
either a visible gradient or a visible mixed second response. -/
theorem large_jet (hM : Bounded A M) (hs : Function.Injective S.e)
    (hω : 0 < ω) (hω' : ω ≤ 1)
    (hpath : ∀ i, 1 ≤ i → i + 1 ≤ n → Nested A.v n i (i + 1) n ω)
    (hB : 0 ≤ B) {a : Fin n} (hd : 1 ≤ |d a|)
    (hsep : jetCost M ^ n * B < ω * |S.separation a|) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ B < |S.gradient d i|) ∨
    ∃ i j, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ B < |S.hessian d i j| := by
  by_contra! h
  have hh := S.jet_bound d hM hs hω hω' hpath hB h a
  rw [abs_mul] at hh
  exact hsep.not_ge ((mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (abs_nonneg _) hd) hω.le).trans hh)

end Mbl.Jacobi.Modes
