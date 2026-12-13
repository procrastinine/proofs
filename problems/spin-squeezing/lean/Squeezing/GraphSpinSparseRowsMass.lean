module

public import Squeezing.GraphSpinSparseFields

@[expose] public section

/-!
# From concentration on sets to a sum of squares
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

/-- If the mass on any m coordinates is at most A m^η, the number
of entries at least u is at most (A/u)^q, q = 1/(1−η). -/
def weakExponent (η : ℝ) := 1/(1-η)

def squareConstant (η : ℝ) :=
  (2:ℝ)^weakExponent η / (1 - (1/2:ℝ)^(2-weakExponent η))

theorem weakExponent_pos (hη : η < 1) : 0 < weakExponent η :=
  div_pos zero_lt_one (sub_pos.mpr hη)

theorem weakExponent_lt (hη : η < 1/2) : weakExponent η < 2 := by
  rw [weakExponent,div_lt_iff₀ (by linarith : (0:ℝ)<1-η)]
  linarith

theorem weakExponent_mul (hη : η < 1) : (1-η)*weakExponent η = 1 := by
  rw [weakExponent,mul_div_cancel₀ _ (sub_pos.mpr hη).ne']

theorem squareConstant_pos (hη : η < 1/2) : 0 < squareConstant η :=
  div_pos (by positivity) (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num)
    (sub_pos.mpr (weakExponent_lt hη))))

theorem squareConstant_eq (hη : η < 1/2) :
    squareConstant η * (1-(1/2:ℝ)^(2-weakExponent η)) = (2:ℝ)^weakExponent η := by
  have hs : 0 < 1-(1/2:ℝ)^(2-weakExponent η) := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr (weakExponent_lt hη)))
  exact div_mul_cancel₀ _ hs.ne'

section Mass
variable {ι : Type*} {f : ι → ℝ} {A U : ℝ}

theorem mass_count (hη : η < 1) (hU : 0 < U)
    (hf : ∀ L : Finset ι, ∑ i ∈ L, f i ≤ A*(L.card:ℝ)^η)
    (S : Finset ι) (hS : S.Nonempty) (hu : ∀ i ∈ S, U ≤ f i) :
    S.card ≤ (A/U)^weakExponent η := by
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hi := (sum_le_sum hu).trans (hf S)
  rw [sum_const,nsmul_eq_mul] at hi
  have hj : (S.card:ℝ)^(1-η) ≤ A/U := by
    rw [Real.rpow_sub hs,Real.rpow_one,div_le_div_iff₀ (by positivity) hU]
    exact hi
  have hh := Real.rpow_le_rpow (by positivity) hj (weakExponent_pos hη).le
  rwa [←Real.rpow_mul hs.le,weakExponent_mul hη,Real.rpow_one] at hh

private theorem mass_high (hη : η < 1/2) (hA : 0 ≤ A) (hU : 0 < U)
    (hf : ∀ L : Finset ι, ∑ i ∈ L, f i ≤ A*(L.card:ℝ)^η)
    (S : Finset ι) (hS : S.Nonempty) (hl : ∀ i ∈ S, U/2 ≤ f i) (hu : ∀ i ∈ S, f i ≤ U) :
    ∑ i ∈ S, f i^2 ≤ (2:ℝ)^weakExponent η*A^weakExponent η*U^(2-weakExponent η) := by
  have hh := mass_count (by linarith : η<1) (half_pos hU) hf S hS hl
  have hb : ∑ i ∈ S, f i^2 ≤ ∑ _i ∈ S, U^2 := sum_le_sum fun i hi =>
    pow_le_pow_left₀ ((half_pos hU).le.trans (hl i hi)) (hu i hi) _
  rw [sum_const,nsmul_eq_mul] at hb
  refine (hb.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))).trans_eq ?_
  rw [show A/(U/2) = 2*A/U by ring,Real.div_rpow (by positivity) hU.le,
    Real.mul_rpow (by norm_num) hA,Real.rpow_sub hU,Real.rpow_two]
  ring

/-- Removing entries larger than half the maximum leaves an array
with the same set bound. Its contribution decays geometrically
because q < 2. -/
theorem mass_square (hη : η < 1/2) (hA : 0 ≤ A)
    (hn : ∀ i, 0 ≤ f i) (hf : ∀ L : Finset ι, ∑ i ∈ L, f i ≤ A*(L.card:ℝ)^η)
    (S : Finset ι) (hU : 0 ≤ U) (hu : ∀ i ∈ S, f i ≤ U) :
    ∑ i ∈ S, f i^2 ≤ squareConstant η*A^weakExponent η*U^(2-weakExponent η) := by
  have hc := squareConstant_pos hη
  have he := weakExponent_lt hη
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, 0 < f i
    · obtain ⟨i,hi,hf'⟩ := h
      obtain ⟨j,hj,hj'⟩ := S.exists_max_image f ⟨i,hi⟩
      have hj₀ := hf'.trans_le (hj' i hi)
      let P := fun i => f j/2 ≤ f i
      have hh : (S.filter P).Nonempty := ⟨j,mem_filter.mpr ⟨hj,half_le_self hj₀.le⟩⟩
      have hs : S.filter (fun i => ¬P i) ⊂ S :=
        filter_ssubset.mpr ⟨j,hj,not_not.mpr (half_le_self hj₀.le)⟩
      have hl := mass_high hη hA hj₀ hf _ hh (fun _ hi => (mem_filter.mp hi).2)
        (fun i hi => hj' i (mem_filter.mp hi).1)
      have hr := ih _ hs (half_pos hj₀).le fun i hi => le_of_not_ge (mem_filter.mp hi).2
      rw [←sum_filter_add_sum_filter_not S P]
      refine (add_le_add hl hr).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj₀.le (hu j hj)
          (sub_nonneg.mpr he.le)) (by positivity)))
      rw [show f j/2 = 1/2*f j by ring,Real.mul_rpow (by norm_num) hj₀.le]
      linear_combination -A^weakExponent η*(f j)^(2-weakExponent η)*squareConstant_eq hη
    push Not at h
    have hz : ∑ i ∈ S, f i^2 = 0 := sum_eq_zero fun i hi => by
      rw [le_antisymm (h i hi) (hn i),zero_pow (by decide : 2≠0)]
    rw [hz]
    positivity

end Mass

end Squeezing.GraphSpin.Sparse
