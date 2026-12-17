import Kpz.ThermalRegister.LeadingAxes

/-!
# Root steps for the tensor product of a representation and its dual

Weights in the dual tensor product are sums of orthogonal long roots.
Their squared distances turn the usual spin selection rule into
a unit step. The Casimir formula then fixes the height dependence
of every edge.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

variable {I : Type} [Fintype I] {κ : ℝ} {q : I → ℝ} {s : ℕ}

variable {L : Type} [Fintype L] {Γ : LongRoots I L} {ρ : L → ℝ}

/-- A fixed list of roots and a common normalization for the
quadratic Casimir suffice for every width. -/
structure DualRoots (S : PairSpectrum A (contra A) J) (s : ℕ)
    (κ : ℝ) (Γ : LongRoots I L) (ρ : L → ℝ) where
  m : J → I → ℕ
  highest : J → L → ℝ
  offset : ℝ
  bounded : ∀ j i, m j i ≤ s
  coordinates : ∀ j, highest j = Γ.lower (fun i => m j i)
  distinct : Function.Injective highest
  casimir : ∀ j, S.x j = κ * (highest j ⬝ᵥ highest j + 2 * (ρ ⬝ᵥ highest j))/2 + offset
  selection : ∀ ⦃j k⦄, S.graph.Adj j k → (highest j - highest k) ⬝ᵥ (highest j - highest k) ≤ 2

namespace DualRoots

variable (C : DualRoots S s κ Γ ρ)

def origin (Γ : LongRoots I L) (ρ : L → ℝ) (i : I) := (1 + ρ ⬝ᵥ Γ.γ i) / 2

lemma positive (hρ : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i) (i : I) : 0 < origin Γ ρ i :=
  div_pos (add_pos_of_pos_of_nonneg one_pos (hρ i)) (by norm_num)

lemma expansion (j : J) :
    S.x j = κ * (∑ i, ((C.m j i:ℝ)^2 + C.m j i * (ρ ⬝ᵥ Γ.γ i))) + C.offset := by
  rw [C.casimir, C.coordinates, Γ.lower_norm]
  simp only [LongRoots.lower, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Finset.sum_add_distrib]
  ring

def steps : RootSteps S s κ (origin Γ ρ) where
  pos := C.m
  bound := C.bounded
  step {j k} he := by
    have hc (l : J) : -C.highest l = (0:L → ℝ) - Γ.lower (fun i => C.m l i) := by
      rw [C.coordinates, zero_sub]
    apply Γ.step (hc j) (hc k) (fun hn => C.distinct.ne he.ne (neg_injective hn))
    rw [← neg_sub_neg, neg_neg, neg_neg]
    exact C.selection he.symm
  gap {j k i} h := by
    rw [C.expansion, C.expansion, add_sub_add_right_eq_sub, ← mul_sub,
      ← sum_sub_distrib, sum_eq_single i]
    · rw [h.1, origin]
      push_cast
      ring
    · intro l _ hl
      rw [h.2 l hl, sub_self]
    · simp

end DualRoots

end Kpz.ThermalRegister
