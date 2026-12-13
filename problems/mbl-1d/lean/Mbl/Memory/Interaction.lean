module

public import Mbl.Memory.Division
public import Mbl.Memory.LightCone

/-!
# Restricting the perturbation to terms that meet a region

When testing an observable localized in a region, all disjoint terms can
be discarded before any norm estimate. The resulting reduced perturbation
may depend on the region. This also permits perturbations supplied directly
by their actions on a sequence of regions.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L]
    {σ : I → Type*} [∀ i, Fintype (σ i)]
    {S T : Finset I} {A V : Op σ} {M : ℝ}

/-- A Hermitian representative agrees with the perturbation on every
commutator tested in `S`. Only the representative needs to be small. -/
def Reduces (V : Op σ) (S T : Finset I) (M : ℝ) : Prop :=
  ∃ W : Op σ, W.IsHermitian ∧ OnSites T W ∧ Rows W M ∧
    ∀ A, OnSites S A → residual V A = residual W A

/-- A bound on the local action at each step, including the final
residual. Its support need not be controlled at the final step. -/
structure Admissible (V : Op σ) (S T : ℕ → Finset I) (m : ℕ) (M : ℝ) : Prop where
  hermitian : V.IsHermitian
  step : ∀ r < m, Reduces V (S r) (T r) M
  last : Reduces V (S m) Finset.univ M

/-- Indices of terms whose chosen supports meet a set of sites. -/
def touching (R : L → Finset I) (S : Finset I) : Finset L :=
  Finset.univ.filter fun l => ¬ Disjoint (R l) S

omit [Fintype I] in
theorem mem_touching {R : L → Finset I} {l : L} :
    l ∈ touching R S ↔ ¬ Disjoint (R l) S := by simp [touching]

omit [Fintype I] in
theorem touching_mono (R : L → Finset I) (hst : S ⊆ T) : touching R S ⊆ touching R T :=
  fun _ hl => mem_touching.mpr fun hd => mem_touching.mp hl (hd.mono_right hst)

variable [∀ i, DecidableEq (σ i)] {F : L → Op σ} {R : L → Finset I}

/-- Removing all disjoint terms leaves the commutator unchanged. -/
theorem residual_touching (hf : ∀ l, OnSites (R l) (F l)) (ha : OnSites S A) :
    residual (∑ l, F l) A = residual (∑ l ∈ touching R S, F l) A := by
  unfold residual
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
  have hd : Disjoint (R l) S := by_contra fun hn => hl (mem_touching.mpr hn)
  exact sub_eq_zero.mpr ((hf l).commute ha hd).symm.eq

omit [Fintype L] in
theorem sum_hermitian (hh : ∀ l, (F l).IsHermitian) (s : Finset L) :
    (∑ l ∈ s, F l).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (selfAdjoint_finite_sum (fun l => (hh l).isSelfAdjoint) s)

variable [∀ i, Nonempty (σ i)]

theorem reduces_of_terms (hh : ∀ l, (F l).IsHermitian) (hf : ∀ l, OnSites (R l) (F l))
    (hm : ∑ l ∈ touching R S, rowNorm (F l) ≤ M)
    (hr : ∀ l ∈ touching R S, F l ≠ 0 → R l ⊆ T) :
    Reduces (∑ l, F l) S T M := by
  refine ⟨_, sum_hermitian hh (touching R S), onSites_sum _ ?_,
    (rows_sum (f := fun l => rowNorm (F l)) _ fun l _ => rows_rowNorm _).mono hm,
    fun _ ha => residual_touching hf ha⟩
  intro l hl
  by_cases hz : F l = 0
  · rw [hz]
    exact onSites_zero _
  · exact (hf l).mono (hr l hl hz)

/-- A finite interaction with an absolute row sum budget over all
terms meeting the last region. Terms disjoint from it are unrestricted. -/
structure Interaction (R : L → Finset I) (F : L → Op σ) (S T : ℕ → Finset I)
    (m : ℕ) (M : ℝ) : Prop where
  hermitian : ∀ l, (F l).IsHermitian
  supported : ∀ l, OnSites (R l) (F l)
  mass : ∑ l ∈ touching R (S m), rowNorm (F l) ≤ M
  range : ∀ r < m, ∀ l ∈ touching R (S r), F l ≠ 0 → R l ⊆ T r

theorem Interaction.admissible {S T : ℕ → Finset I} {m : ℕ}
    (h : Interaction R F S T m M) (hs : ∀ r < m, S r ⊆ S m) :
    Admissible (∑ l, F l) S T m M where
  hermitian := sum_hermitian h.hermitian _
  step r hr := by
    apply reduces_of_terms h.hermitian h.supported _ (h.range r hr)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (touching_mono R (hs r hr))
      fun _ _ _ => rowNorm_nonneg _).trans h.mass
  last := reduces_of_terms h.hermitian h.supported h.mass fun _ _ _ => Finset.subset_univ _

end ProductSystem
end Mbl.Memory
