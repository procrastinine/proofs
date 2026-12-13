module

public import Mbl.Jacobi.MobileWithin

/-!
# Many-body spacing with conserved and mobile occupations

The two tests apply to the eigenvalues of the whole spin Hamiltonian,
including pairs with different conserved labels. The scales depend
separately on the strength κ of the chosen coordinates within each
sector and the minimum distance η between field expectations across
sectors.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory Function
open scoped ENNReal

namespace Mbl.Jacobi.Mobile

open Probability

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    (S : Ω → Mobile I) {κ η ρ β M s z w : ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- A configuration includes the conserved labels and only the mobile
bits present for those labels. -/
abbrev Basis := Σ τ, (S τ).Config

/-- The direct sum of exchange Hamiltonians in the physical basis. -/
def system (x : I → ℝ) : Matrix (Basis S) (Basis S) ℂ :=
  blockDiagonal' fun τ => (S τ).hamiltonian x

theorem system_levels (x : I → ℝ) :
    HasLevels (system S x) (fun a => (S a.1).energy x a.2) :=
  Sectors.spectrum (fun τ => (S τ).block) x

theorem system_hermitian (x : I → ℝ) : (system S x).IsHermitian := (system_levels S x).hermitian

/-- The entry constraint need only hold at the sample being tested.
Neither scalar offsets nor overall field shifts appear in this bound. -/
def Cutoff (M : ℝ) (x : I → ℝ) : Prop :=
  ∀ τ, Bounded ((S τ).chain.sample ((S τ).potential x)) M

/-- Total cost of the sector tests plus the cross-sector estimate. -/
def cost (M ρ κ η β s : ℝ) :=
  (∑ τ, spinBase M (ρ / κ ^ β) β s ^ (S τ).m) +
    Fintype.card I * (2 * (Fintype.card (Basis S) : ℝ) ^ 2 * (ρ * (8 / η) ^ β))

def scale (κ η : ℝ) := min 1 (min κ η)

lemma scale_pos (hκ : 0 < κ) (hη : 0 < η) : 0 < scale κ η :=
  lt_min zero_lt_one (lt_min hκ hη)

omit [DecidableEq I] in
private lemma cross_cost {m : ℕ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hs : 0 < s) (hsβ : s < β) (hz : 0 < z) (hz' : z ≤ 1) :
    (Fintype.card I : ℝ≥0∞) *
      (2 * (m : ℝ≥0∞) ^ 2 * powerLaw ρ β (8 * z ^ (1 + β + 2*s) / η)) ≤
    powerLaw (Fintype.card I * (2 * (m : ℝ) ^ 2 * (ρ * (8 / η) ^ β))) (s * β) z := by
  have hb := hs.trans hsβ
  have hh : z ^ ((1 + β + 2*s) * β) ≤ z ^ (s * β) :=
    Real.rpow_le_rpow_of_exponent_ge hz hz'
      (mul_le_mul_of_nonneg_right (by linarith) hb.le)
  have he : 8 * z ^ (1 + β + 2*s) / η = 8 / η * z ^ (1 + β + 2*s) := by ring
  rw [powerLaw, he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz.le,
    ← mul_assoc ρ, powerLaw, mul_assoc (Fintype.card I : ℝ), mul_assoc (2 * (m : ℝ) ^ 2)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  gcongr

/-- Both optimized scales for every pair of physical levels. -/
theorem physical_scaled_on
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hz : 0 < z) (hz' : z < 1) :
    μ {x | Cutoff S M x ∧ PhysicalTest (system_hermitian S)
      (z ^ (1 + β + 2*s)) (min κ η * z ^ (1 + β + s)) x} ≤
      powerLaw (cost S M ρ κ η β s) (s * β) z := by
  have hb := hs.trans hsβ
  have hr : min κ η * z ^ (1 + β + s) < η :=
    (mul_lt_of_lt_one_right (lt_min hκ hη)
      (Real.rpow_lt_one hz.le hz' (by positivity))).trans_le (min_le_right _ _)
  have hh := Sectors.physical_measure_on (fun τ => (S τ).block)
    (fun τ x => Bounded ((S τ).chain.sample ((S τ).potential x)) M)
    hμ (show 0 < z ^ (1 + β + 2*s) by positivity) hη (fun τ σ h => (hg τ σ h).block) hr
  have hB : 0 ≤ spinBase M (ρ / κ ^ β) β s := zero_le_one.trans
    (spacingBase_ge_one 2 (by norm_num) hM (by positivity) hsβ)
  refine hh.trans ?_
  conv_rhs => rw [cost,powerLaw,add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine add_le_add (sum_le_sum fun τ _ => ?_) (cross_cost hρ hη hs hsβ hz hz'.le)
  refine (measure_mono ?_).trans (pair_scaled_on (ha τ) hκ hμ hρ hs hsβ hβ hM hz)
  rintro x ⟨h,hx⟩
  exact ⟨h,PairTest.mono hx le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩

/-- A common energy and derivative threshold, with arbitrary field
support. For bounded entries the cutoff event may be omitted. -/
theorem physical_spacing_on
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hw : 0 < w) :
    μ {x | Cutoff S M x ∧ PhysicalTest (system_hermitian S) w w x} ≤
      powerLaw (max 1 (cost S M ρ κ η β s)) (spacingExponent β s) (w / scale κ η) := by
  have hb := hs.trans hsβ
  have hd := scale_pos hκ hη
  have hp := div_pos hw hd
  by_cases h : w / scale κ η < 1
  · let z := (w / scale κ η) ^ (1 + β + 2*s)⁻¹
    have hz : 0 < z := by unfold z; positivity
    have hz' : z < 1 := Real.rpow_lt_one hp.le h (by positivity)
    have he : scale κ η * z ^ (1 + β + 2*s) = w := by
      unfold z
      rw [Real.rpow_inv_rpow hp.le (by positivity : 1 + β + 2*s ≠ 0)]
      field_simp
    have hwg : w ≤ z ^ (1 + β + 2*s) := he.symm.le.trans
      (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
    have hwr : w ≤ min κ η * z ^ (1 + β + s) :=
      he.symm.le.trans (mul_le_mul (min_le_right _ _)
        (Real.rpow_le_rpow_of_exponent_ge hz hz'.le (by linarith))
        (by positivity) (lt_min hκ hη).le)
    have hh := physical_scaled_on S hμ hρ hs hsβ hβ hκ ha hη hg hM hz hz'
    rw [powerLaw, show z ^ (s * β) = (w / scale κ η) ^ spacingExponent β s by
      unfold z spacingExponent
      rw [← Real.rpow_mul hp.le, div_eq_mul_inv (s*β), mul_comm _ (s*β)]] at hh
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _))))
    rintro x ⟨hc,hx⟩
    exact ⟨hc,PhysicalTest.mono hx hwg hwr⟩
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow (le_of_not_gt h) (spacingExponent_pos hs hsβ).le)))

theorem physical_scaled
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hbound : ∀ᵐ x ∂μ, Cutoff S M x) (hz : 0 < z) (hz' : z < 1) :
    μ {x | PhysicalTest (system_hermitian S)
      (z ^ (1 + β + 2*s)) (min κ η * z ^ (1 + β + s)) x} ≤
      powerLaw (cost S M ρ κ η β s) (s * β) z := by
  refine (measure_mono_ae ?_).trans
    (physical_scaled_on S hμ hρ hs hsβ hβ hκ ha hη hg hM hz hz')
  exact hbound.mono fun _ hx hh => ⟨hx,hh⟩

theorem physical_spacing
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hbound : ∀ᵐ x ∂μ, Cutoff S M x) (hw : 0 < w) :
    μ {x | PhysicalTest (system_hermitian S) w w x} ≤
      powerLaw (max 1 (cost S M ρ κ η β s)) (spacingExponent β s) (w / scale κ η) := by
  refine (measure_mono_ae ?_).trans
    (physical_spacing_on S hμ hρ hs hsβ hβ hκ ha hη hg hM hw)
  exact hbound.mono fun _ hx hh => ⟨hx,hh⟩

end Mbl.Jacobi.Mobile
