module

public import Squeezing.RadiusTorque

@[expose] public section

/-!
# The torque of a subset of the averaging rows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Complex (I)

def restrictRows (B : Mat N) (C : Finset (Fin N)) : Mat N :=
  Matrix.of fun i j => if i ∈ C then B i j else 0

def piece (A B : Mat N) (Δ : ℝ) (i : Fin N) : Op N :=
  -((velocity Δ:ℂ) • (field A Z i * mix B (count A) i + mix B (count A) i * field A Z i))

def partialTorque (A B : Mat N) (Δ : ℝ) (C : Finset (Fin N)) : Op N :=
  ∑ i ∈ C, piece A B Δ i

theorem piece_sum (ha : Averages A d) (hb : Mixer B Δ K) :
    ∑ i, piece A B Δ i = residual (profile A B) Δ := by
  rw [residual_exact ha hb,pair_eq B (field A Z),pair]
  simp only [piece,Finset.sum_neg_distrib,← Finset.smul_sum,Finset.sum_add_distrib]
  rw [add_comm,Finset.sum_comm (f:=fun i j => (B i j:ℂ) • (count A i * field A Z j))]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  simp only [mix,Finset.sum_mul,GibbsSymmetry.scalar_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hb.symm.apply i j]

theorem restricted_mix {E : Type} [AddCommMonoid E] [Module ℂ E]
    (B : Mat N) (C : Finset (Fin N)) (f : Fin N → E) (i : Fin N) :
    mix (restrictRows B C) f i = if i ∈ C then mix B f i else 0 := by
  by_cases hi : i ∈ C <;> simp [mix,restrictRows,hi]

theorem masked_contraction (hb : Mixer B Δ K) (C : Finset (Fin N))
    (f : Fin N → ℂ) : ∑ i, ‖mix (restrictRows B C) f i‖^2 ≤ ∑ i, ‖f i‖^2 := by
  refine le_trans ?_ (hb.contract f)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [restricted_mix]
  split
  · exact le_rfl
  · simp

theorem masked_order (A B : Mat N) (Δ : ℝ) (C : Finset (Fin N)) :
    partialTorque A B Δ C = -((velocity Δ:ℂ) •
      ((2:ℂ) • pair (restrictRows B C) (field A Z) (count A) +
        I • row Y (fun k => profile A (restrictRows B C) k k))) := by
  let R := restrictRows B C
  have he : (∑ i, mix R (count A) i * field A Z i) - pair R (field A Z) (count A) =
      I • row Y (fun k => profile A R k k) := by
    rw [←diagonal_field,pair]
    simp only [mix,Finset.sum_mul,GibbsSymmetry.scalar_mul,Finset.smul_sum,
      ←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hh : field (cut A A j) Y i = field (cut A A i) Y j := by
      unfold field
      congr 1
      funext k
      exact mul_comm _ _
    rw [←GibbsSymmetry.scalar_sub,←ad_eq,turn_z.action,hh]
    module
  have hs : partialTorque A B Δ C = -((velocity Δ:ℂ) •
      (pair R (field A Z) (count A) + ∑ i, mix R (count A) i * field A Z i)) := by
    rw [partialTorque,pair_eq,←Finset.sum_add_distrib,Finset.smul_sum,←Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr (s₁:=C) (s₂:=C) rfl (f:=piece A B Δ)
      (g:=fun i => -((velocity Δ:ℂ) • (field A Z i * mix R (count A) i +
        mix R (count A) i * field A Z i))) ?_) (Finset.sum_subset (Finset.subset_univ C) ?_)
    · intro i hi
      simp [piece,R,restricted_mix,hi]
    · intro i _ hi
      simp [R,restricted_mix,hi]
  change partialTorque A B Δ C = -((velocity Δ:ℂ) •
      ((2:ℂ) • pair R (field A Z) (count A) + I • row Y (fun k => profile A R k k)))
  rw [hs,←he]
  module


theorem masked_row (hb : Mixer B Δ K) (A : Mat N) (C : Finset (Fin N)) (v : Space N) :
    ‖pair (restrictRows B C) (field A Z) (count A) v‖^2 ≤
      ∑ i, mass (field A Z) (count A i v) := by
  rw [pair_eq,sum_apply]
  simp only [mul_apply_eq_comp]
  refine (commuting_row (field_star z_axis A) (fields_commute A Z)
    (fun i => mix (restrictRows B C) (count A) i v)).trans ?_
  refine le_trans ?_ (mass_mix hb (field A Z) (count A) v)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [restricted_mix]
  split
  · exact le_rfl
  · simp

theorem partial_error (ha : Averages A d) (hb : Mixer B Δ K) (C : Finset (Fin N)) (t : ℝ) :
    ‖partialTorque A B Δ C (flow (profile A B) Δ t (plusX N))‖ ≤
      16*K^2 * Real.sqrt N * d * budget K (N*d) t := by
  rw [masked_order,neg_apply,smul_apply,add_apply,smul_apply,smul_apply,norm_neg,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.velocity_pos]
  refine le_trans (mul_le_mul hb.velocity_le (norm_add_le _ _) (norm_nonneg _)
    hb.positive.le) ?_
  rw [norm_smul,norm_smul,Complex.norm_ofNat,Complex.norm_I,one_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (row_pol_of_mass ha hb t _ (masked_row hb A C)) (by norm_num : (0:ℝ) ≤ 2))
    (diagonal_pol_of_abs ha hb t (profile_diag_of_contract ha (masked_contraction hb C))))
      hb.positive.le).trans_eq (by ring)

end Squeezing.Radius
