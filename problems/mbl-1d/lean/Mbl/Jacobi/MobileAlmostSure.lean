module

public import Mbl.Jacobi.MobileUniform

/-!
# Simplicity under unbounded disorder

In a finite system all entries at a given sample have a common finite
bound. Taking the countable union over integer cutoffs removes every
bounded-support assumption from the zero-threshold statement.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory Function
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {Ω : Type*} [Fintype Ω]

theorem exists_bound {n : Ω → ℕ} (A : ∀ τ, Chain (n τ)) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ ∀ τ, Bounded (A τ) m := by
  let J := Σ τ, Fin (n τ + 1)
  let d (a : J) := |(A a.1).v a.2| + |(A a.1).t a.2|
  have hp (a : J) : 0 ≤ d a := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 + ∑ a : J, d a)
  have hm' : 1 ≤ (m : ℝ) :=
    (le_add_of_nonneg_right (sum_nonneg (fun a _ => hp a))).trans hm.le
  have h (τ : Ω) (i : ℕ) (hi : i ≤ n τ) :
      |(A τ).v i| + |(A τ).t i| ≤ (m : ℝ) := by
    let a : J := ⟨τ,i,Nat.lt_succ_of_le hi⟩
    exact (single_le_sum (f := d) (fun b _ => hp b) (mem_univ a)).trans
      ((le_add_of_nonneg_left zero_le_one).trans hm.le)
  exact ⟨m,hm',fun τ => ⟨hm',
    fun i _ hi => (le_add_of_nonneg_right (abs_nonneg _)).trans (h τ i hi),
    fun i hi => (le_add_of_nonneg_left (abs_nonneg _)).trans (h τ i hi)⟩⟩

namespace Mobile

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq Ω]
    (S : Ω → Mobile I) {κ η ρ β : ℝ} {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- The original Hamiltonian is simple almost surely. Its ordered
eigenvalues have ordinary derivatives in all fields, and every pair
has nonzero derivative difference in some field. -/
theorem physical_ae
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hb : 0 < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η) :
    ∀ᵐ x ∂μ, ¬ SmallGap (system S x) 0 ∧
      RegularSpectrum (fun y => (system_hermitian S y).eigenvalues) x := by
  have hs := half_pos hb
  have hsβ := half_lt_self hb
  have hd := scale_pos hκ hη
  have h (m : ℕ) : ∀ᵐ x ∂μ, 1 ≤ (m : ℝ) → Cutoff S m x →
      ¬ PhysicalTest (system_hermitian S) 0 0 x := by
    by_cases hm : 1 ≤ (m : ℝ)
    · have hz : μ {x | Cutoff S m x ∧ PhysicalTest (system_hermitian S) 0 0 x} = 0 := by
        apply null_of_powerLaw (C := max 1 (cost S m ρ κ η β (β/2)))
          (spacingExponent_pos hs hsβ)
        intro w hw
        have ht := mul_pos hw hd
        have h' := physical_spacing_on S hμ hρ hs hsβ hβ hκ ha hη hg hm ht
        rw [mul_div_cancel_right₀ _ hd.ne'] at h'
        refine (measure_mono ?_).trans h'
        rintro x ⟨hx,hh⟩
        exact ⟨hx,PhysicalTest.mono hh ht.le ht.le⟩
      exact ae_iff.mpr (by simpa [hm] using hz)
    · exact Filter.Eventually.of_forall fun _ hh => (hm hh).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨m,hm,hc⟩ := exists_bound (fun τ => (S τ).chain.sample ((S τ).potential x))
  have hgood := hx m hm hc
  exact ⟨fun h' => hgood (Or.inl h'), regularSpectrum_of_good (fun h' => hgood (Or.inr h'))⟩

end Mobile

end Mbl.Jacobi
