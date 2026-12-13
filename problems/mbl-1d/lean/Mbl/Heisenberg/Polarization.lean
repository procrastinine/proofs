module

public import Mbl.Heisenberg.Moment
public import Mbl.Heisenberg.Current
public import Mbl.Heisenberg.Thermal.Hilbert
public import Mbl.Transport.Displacement

/-!
# The signed second moment as a squared Hilbert–Schmidt norm

The sign of an individual correlation is unrestricted. Conservation
applied to all sites together yields positivity of the spatial moment.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime Mbl.Transport Thermal
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {Λ : Finset ℤ} {a b : ℤ}

theorem number_Z {i : ℤ} (h : i ∈ Λ) :
    Z Λ i = (2 : ℂ) • number Λ i - 1 := by
  rw [number, ite_eq_left h, smul_smul, show (2:ℂ) * (1/2) = 1 by norm_num, one_smul]
  abel

lemma total_Z_commute (W : ℝ) (ω : ℤ → ℝ) (a b : ℤ) :
    Commute (H (Finset.Icc a b) W ω) (∑ i ∈ Finset.Icc a b, Z (Finset.Icc a b) i) := by
  let Λ := Finset.Icc a b
  have he : (∑ i ∈ Λ, Z Λ i) = (2 : ℂ) • left Λ b - ∑ _ ∈ Λ, (1 : Op Λ) := by
    rw [left_eq_sum, filter_true_of_mem (show ∀ i ∈ Λ, i ≤ b from fun _ h => (mem_Icc.mp h).2),
      Finset.smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => number_Z hi
  rw [he]
  exact ((left_commute_H_of_end Λ W ω (by simp [Λ])).smul_right _).sub_right
    (Commute.sum_right _ _ _ fun _ _ => Commute.one_right _)

/-- There are b + 1 − i cumulative counts containing the site i. -/
lemma cumulative_eq (a b : ℤ) :
    cumulative (Finset.Icc a b) =
      ∑ i ∈ Finset.Icc a b, (((b : ℝ)+1-i : ℝ) : ℂ) • number (Finset.Icc a b) i := by
  simp_rw [cumulative, left_eq_sum, sum_filter]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (Finset.Icc a b).filter (fun j => i ≤ j) = Finset.Icc i b := by
    ext j
    simp only [mem_filter,mem_Icc] at hi ⊢
    omega
  rw [← sum_filter, he, sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by
    have := (mem_Icc.mp hi).2
    omega)]
  push_cast
  ring

def dipole (Λ : Finset ℤ) (b : ℤ) : Op Λ :=
  ∑ i ∈ Λ, (((b : ℝ)+1-i : ℝ) : ℂ) • Z Λ i

/-- Replacing the Pauli matrix by twice the up-spin number changes
the polarization only by a scalar. -/
lemma dipole_motion (W : ℝ) (ω : ℤ → ℝ) (a b : ℤ) (t : ℝ) :
    let Λ := Finset.Icc a b
    orbit (H Λ W ω) (dipole Λ b) t - dipole Λ b =
      (2:ℂ) • (orbit (H Λ W ω) (cumulative Λ) t - cumulative Λ) := by
  let Λ := Finset.Icc a b
  let A := ∑ i ∈ Λ, (((b : ℝ)+1-i : ℝ) : ℂ) • (1 : Op Λ)
  have he : dipole Λ b = (2:ℂ) • cumulative Λ - A := by
    rw [dipole, cumulative_eq, Finset.smul_sum]
    unfold A
    rw [← sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [number_Z hi, smul_sub, smul_comm]
  have hc : Commute (H Λ W ω) A :=
    Commute.sum_right _ _ _ fun _ _ => (Commute.one_right _).smul_right _
  dsimp only
  rw [he, orbit_sub, orbit_eq_of_commute (H_selfAdjoint _ _ _) hc, sub_sub_sub_cancel_right,
    smul_sub]
  simp only [orbit,mixedOrbit,mul_smul_comm,smul_mul_assoc,Λ]

private lemma weighted_pair (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) (b i j : ℤ) :
    let U := evolution (H_selfAdjoint Λ W ω) t
    let Q := fun k => pack (Z Λ k)
    ((((b:ℝ)+1-i) - ((b:ℝ)+1-j))^2 *
      (⟪Q i, U (Q j) - Q j⟫_ℂ).re) / (Fintype.card (Config Λ) : ℝ) =
      ((i : ℝ) - j)^2 * finiteCorr Λ W ω i j t := by
  dsimp only
  rw [evolution_pack, inner_sub_right, pack_inner, pack_inner, (Z_selfAdjoint _ _).star_eq,
    Complex.sub_re, mul_div_assoc, sub_div, finiteCorr,
    show ∀ x y z : ℝ, (x+1-y-(x+1-z))^2 = (y-z)^2 by intros; ring]
  by_cases hi : i = j
  · simp [hi]
  · have hz := normalizedTrace_Z_mul (Z_supported Λ j) (by simpa using hi : i ∉ ({j} : Finset ℤ))
    unfold normalizedTrace at hz ⊢
    rw [hz,sub_zero]

/-- The volume normalization is the number of sites. The factor four
comes from using up-spin number in place of Pauli Z. -/
theorem moment_identity (a b : ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    let Λ := Finset.Icc a b
    finiteMoment Λ W ω t =
      4 * hsSq (orbit (H Λ W ω) (cumulative Λ) t - cumulative Λ) / (Λ.card : ℝ) := by
  let Λ := Finset.Icc a b
  let hH := H_selfAdjoint Λ W ω
  let U := evolution hH t
  let Q := fun i : ↥Λ => pack (Z Λ i.val)
  let X := fun i : ↥Λ => (b : ℝ)+1-i.val
  have hQ : U (∑ i, Q i) = ∑ i, Q i := by
    unfold Q U
    rw [← map_sum, evolution_pack, sum_coe_sort, orbit_eq_of_commute hH
      (total_Z_commute W ω a b)]
  have he : profile Q (fun i => (X i : ℂ)) = pack (dipole Λ b) := by
    unfold profile Q dipole X
    simp only [map_sum,map_smul]
    exact sum_coe_sort Λ (fun i => (((b:ℝ)+1-i:ℝ) : ℂ) • pack (Z Λ i))
  have hh := spatial_moment hQ X
  rw [he] at hh
  unfold U at hh
  rw [evolution_pack, ← map_sub, dipole_motion, map_smul, norm_smul, mul_pow, pack_norm_sq] at hh
  norm_num only [Complex.norm_ofNat, show (2 : ℝ)^2 = 4 by norm_num] at hh
  dsimp only
  rw [finiteMoment]
  congr 1
  rw [hsSq, ← mul_div_assoc, hh, Finset.sum_div, ← sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => (weighted_pair Λ W ω t b i.val j.val).symm

theorem finiteMoment_nonneg (a b : ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    0 ≤ finiteMoment (Finset.Icc a b) W ω t := by
  rw [moment_identity]
  exact div_nonneg (mul_nonneg (by norm_num) (hsSq_nonneg _)) (by positivity)

end Mbl.Heisenberg
