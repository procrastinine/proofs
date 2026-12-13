module

public import Squeezing.SharpPressureSite

@[expose] public section

/-!
# Product probabilities for simultaneous spin measurements
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed SpinTraces OAT ThermalQuench Exchange
open ProductEnergy NormedSpace GibbsSymmetry
open Finset hiding diag
open scoped InnerProductSpace

variable {N : ℕ} {σ : Op N} {A : Fin N → Single} {z : ℝ}

def measured (σ : Op N) (A : Fin N → Single) (i : Fin N) := mag σ (A i) i
def bias (σ : Op N) (A : Fin N → Single) (z : ℝ) (i : Fin N) :=
  (1+z*measured σ A i)/2
def centered (σ : Op N) (A : Fin N → Single) (z : ℝ) (i : Fin N) (s : Bool) :=
  (sgn s-z*measured σ A i)/2

theorem readout_law (d : Density σ) (ha : ∀ i, Axis (A i)) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Coin (bias σ A z) (centered σ A z) := by
  have hb (i) : |z*measured σ A i| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz.2.le).trans
      ((mean_norm d (localOp (A i) i)).trans ((ha i).norm i))
  refine ⟨fun i => ?_,fun i s => ?_,fun i => ?_⟩
  · obtain ⟨hl,hu⟩ := abs_le.mp (hb i)
    unfold bias
    constructor <;> linarith
  · obtain ⟨hl,hu⟩ := abs_le.mp (hb i)
    rw [abs_le,centered]
    cases s <;> norm_num [sgn] <;> constructor <;> linarith
  norm_num [bias,centered,sgn,coin]
  ring

theorem fields_entry (d : Density σ) (ha : ∀ i, Axis (A i)) (hz : z ∈ Set.Ico (0:ℝ) 1)
    {u : Space N} (hu : ‖u‖ = 1) {b : Config N}
    (he : ∀ i, localOp (A i) i u = (sgn (b i):ℂ) • u) (s : Finset (Fin N)) :
    ⟪u,exp (∑ i ∈ s, (field z (radius σ i):ℂ) • aligned σ i) u⟫_ℂ =
      ∏ i ∈ s, ((Real.exp (sitePressure (field z (radius σ i)) (radius σ i)) *
        coin (bias σ A z i) (b i):ℝ):ℂ) := by
  let +nondep : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℂ (Op N)
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty,exp_zero,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  | @insert i s hi ih =>
    let H := ∑ j ∈ s, (field z (radius σ j):ℂ) • aligned σ j
    have h₁ : Commute ((field z (radius σ i):ℂ) • aligned σ i) H :=
      Commute.sum_right _ _ _ (fun j hj =>
        commute_scales (aligned_commutes σ (by rintro rfl; contradiction : i ≠ j)) _ _)
    have h₂ : Commute (localOp (A i) i) (exp H) :=
      (Commute.sum_right s (fun j => (field z (radius σ j):ℂ) • aligned σ j) _ (fun j hj =>
        commute_scale (commutes_off _ (by rintro rfl; contradiction : i ≠ j) _ _ _) _)).exp_right
    have hv : localOp (A i) i (exp H u) = (sgn (b i):ℂ) • exp H u := by
      rw [←mul_apply_eq_comp,h₂.eq,mul_apply_eq_comp,he,map_smul]
    rw [sum_insert hi,exp_add_of_commute h₁,mul_apply_eq_comp,
      tilted_entry d hz (ha i) (he i) hv,prod_insert hi]
    unfold H
    rw [ih]
    rfl

theorem fields_probability (d : Density σ) (ha : ∀ i, Axis (A i))
    (hz : z ∈ Set.Ico (0:ℝ) 1) {u : Space N} (hu : ‖u‖ = 1) {b : Config N}
    (he : ∀ i, localOp (A i) i u = (sgn (b i):ℂ) • u) :
    expval (exp (fields σ z)) u = Real.exp (pressure σ z) * massCoin (bias σ A z) b := by
  rw [expval,fields,fields_entry d ha hz hu he]
  simp only [←Complex.ofReal_prod,Complex.ofReal_re,prod_mul_distrib,←Real.exp_sum,
    massCoin,pressure]

end Squeezing.SharpPressure
