import Gacs.CA

/-!
# The Hilbert--Schmidt norm of a partial trace

Use a real orthonormal string basis. For each basis element `p`,
`s p` is the set where it is nonidentity. Restricting to elements
supported in `S` represents normalized partial trace onto `S`.
-/

open Finset

noncomputable section

namespace Gacs.Depolarization

variable {X P : Type*} [DecidableEq X] (s : P → Finset X)

def part (S : Finset X) (v : P → ℝ) (p : P) : ℝ := if s p ⊆ S then v p else 0

variable [Fintype P]

def energy (S : Finset X) (v : P → ℝ) := ∑ p, (part s S v p)^2

def loss (S : Finset X) (v : P → ℝ) (i : X) :=
  energy s S v - energy s (S.erase i) v

theorem energy_nonneg (S : Finset X) (v : P → ℝ) : 0 ≤ energy s S v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem nested (v : P → ℝ) {A B : Finset X} (h : A ⊆ B) :
    ∑ p, (part s B v p - part s A v p)^2 = energy s B v - energy s A v := by
  rw [energy, energy, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro p _
  by_cases hp : s p ⊆ A
  · simp [part, hp, hp.trans h]
  · simp [part, hp]

theorem monotone (v : P → ℝ) {A B : Finset X} (h : A ⊆ B) :
    energy s A v ≤ energy s B v := by
  rw [← sub_nonneg, ← nested s v h]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem loss_nonneg (S : Finset X) (v : P → ℝ) (i : X) : 0 ≤ loss s S v i :=
  sub_nonneg.mpr (monotone s v (erase_subset i S))

theorem loss_eq (S : Finset X) (v : P → ℝ) (i : X) :
    loss s S v i = ∑ p, if i ∈ s p then (part s S v p)^2 else 0 := by
  rw [loss, ← nested s v (erase_subset i S)]
  refine sum_congr rfl ?_
  intro p _
  simp only [part, erase_eq, subset_sdiff, disjoint_singleton_right]
  by_cases hp : i ∈ s p <;> simp [hp]

theorem total_loss (S : Finset X) (v : P → ℝ) :
    ∑ i ∈ S, loss s S v i = ∑ p, (s p).card * (part s S v p)^2 := by
  simp only [loss_eq]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p _
  by_cases hp : s p ⊆ S
  · rw [sum_ite_mem S (s p) (fun _ => (part s S v p)^2), inter_eq_right.mpr hp]
    simp
  · simp [part, hp]

/-- A string counted on the left must occur in at least one of the
one-site losses on the right. -/
theorem remove_set (S F : Finset X) (v : P → ℝ) :
    energy s S v - energy s (S \ F) v ≤ ∑ i ∈ S ∩ F, loss s S v i := by
  simp only [energy, ← sum_sub_distrib, loss_eq]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro p _
  have hn (i : X) (hi : i ∈ S ∩ F) : 0 ≤
      if i ∈ s p then (part s S v p)^2 else 0 := by
    split <;> positivity
  by_cases hp : s p ⊆ S
  · by_cases hf : Disjoint (s p) F
    · have hs := sum_nonneg hn
      simpa [part, hp, subset_sdiff, hf] using hs
    · obtain ⟨i,hi,hFi⟩ := not_disjoint_iff.mp hf
      have h := single_le_sum hn (mem_inter.mpr ⟨hp hi,hFi⟩)
      simp only [ite_eq_left hi] at h
      exact le_trans (sub_le_self _ (sq_nonneg _)) h
  · refine le_trans ?_ (sum_nonneg hn)
    rw [part, ite_eq_right hp, zero_pow (by norm_num : 2 ≠ 0)]
    exact sub_nonpos.mpr (sq_nonneg _)

theorem energy_deriv {v : ℝ → P → ℝ} {b : P → ℝ} {t : ℝ}
    (h : ∀ p, HasDerivAt (fun u => v u p) (b p) t) (S : Finset X) :
    HasDerivAt (fun u => energy s S (v u)) (2 * ∑ p, part s S (v t) p * b p) t := by
  rw [mul_sum]
  apply HasDerivAt.fun_sum (A := fun p u => (part s S (v u) p)^2)
  intro p _
  by_cases hp : s p ⊆ S
  · simpa [part, hp, mul_assoc] using (h p).fun_pow 2
  · simpa [part, hp] using hasDerivAt_const t (0 : ℝ)

end Gacs.Depolarization
