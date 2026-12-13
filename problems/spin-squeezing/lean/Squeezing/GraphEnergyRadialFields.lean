module

public import Squeezing.GraphEnergyRadialSecond

@[expose] public section

/-!
# Pointwise fluctuations of local fields in the energy basis
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField WeightedTorque
variable {P : Mat N} {u v : ℝ} {A B : Single} {w : Space N}

/-- All unscaled discarded fields, at one site in a given vector. -/
def fluct (P : Mat N) (w : Space N) (i : Fin N) : ℝ :=
  ‖row X ((P-uniform N) i) w‖ + ‖row Y ((P-uniform N) i) w‖ + ‖row Z (P i) w‖

theorem fluct_nonneg (P : Mat N) (w : Space N) (i : Fin N) : 0 ≤ fluct P w i := by
  unfold fluct
  positivity

theorem fluct_planar (ha : A = X ∨ A = Y) (P : Mat N) (w : Space N) (i : Fin N) :
    ‖row A ((P-uniform N) i) w‖ + ‖row Z (P i) w‖ ≤ fluct P w i := by
  rw [fluct]
  rcases ha with rfl|rfl
  · exact add_le_add_left (le_add_of_nonneg_right (norm_nonneg _)) _
  exact add_le_add_left (le_add_of_nonneg_left (norm_nonneg _)) _

theorem fluct_axial (P : Mat N) (w : Space N) (i : Fin N) :
    ‖row Z (P i) w‖ ≤ fluct P w i :=
  le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem fluct_field (ha : A = X ∨ A = Y) (P : Mat N) (w : Space N) (i : Fin N) :
    ‖row A ((P-uniform N) i) w‖ ≤ fluct P w i :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (fluct_planar ha P w i)

theorem fluct_square (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    ∑ i, (fluct P w i)^2 ≤ 3 * energyLoss P w := by
  have hw := h.symm.sub (uniform_symm N)
  have he (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  refine (Finset.sum_le_sum fun i _ => he ‖row X ((P-uniform N) i) w‖
    ‖row Y ((P-uniform N) i) w‖ ‖row Z (P i) w‖).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←component_norms x_axis hw,←component_norms y_axis hw,←component_norms z_axis h.symm,
    regular_square h hn,component_add,form_add,energyLoss,Sharp.fields,evaluate]
  linarith only [abs_nonneg (expval (inPlane (P-uniform N)) w),
    abs_nonneg (expval (component Z (P-uniform N)) w)]

def around (P : Mat N) (w : Space N) (i : Fin N) : ℝ :=
  ∑ j, P i j * fluct P w j

def overall (P : Mat N) (w : Space N) : ℝ := (N:ℝ)⁻¹ * ∑ i, fluct P w i

def spread (P : Mat N) (w : Space N) (i : Fin N) : ℝ :=
  fluct P w i + around P w i + overall P w + (N:ℝ)⁻¹

theorem around_nn (h : Regular P 0) (w : Space N) (i : Fin N) : 0 ≤ around P w i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (h.nonneg le_rfl _ _) (fluct_nonneg _ _ _)

theorem overall_nn (P : Mat N) (w : Space N) : 0 ≤ overall P w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fluct_nonneg _ _ _)

theorem around_sq (h : Regular P 0) (w : Space N) :
    ∑ i, (around P w i)^2 ≤ ∑ i, (fluct P w i)^2 := by
  refine (Finset.sum_le_sum fun i _ => Sharp.column_contraction h i (fluct P w)).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ∑ i, P i j = 1 :=
    (Finset.sum_congr rfl fun i _ => h.symm.apply j i).trans (h.rows j)
  rw [←Finset.sum_mul,he,one_mul]

theorem overall_sq (hn : 0 < N) (P : Mat N) (w : Space N) :
    N * (overall P w)^2 ≤ ∑ i, (fluct P w i)^2 := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) (fluct P w)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [overall,mul_pow,←mul_assoc,sq,←mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
  exact (inv_mul_le_iff₀ hn').mpr he

theorem spread_square (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    ∑ i, (spread P w i)^2 ≤ 4*(9*energyLoss P w + 1) := by
  have hh (x y z t : ℝ) : (x+y+z+t)^2 ≤ 4*(x^2+y^2+z^2+t^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-t),
      sq_nonneg (y-z),sq_nonneg (y-t),sq_nonneg (z-t)]
  refine (Finset.sum_le_sum fun i _ => hh (fluct P w i) (around P w i)
    (overall P w) (N:ℝ)⁻¹).trans ?_
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hm : (N:ℝ) * (N:ℝ)⁻¹^2 ≤ 1 := by
    rw [sq,←mul_assoc,mul_inv_cancel₀ (show (N:ℝ) ≠ 0 by positivity),one_mul]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  linarith only [around_sq h w,overall_sq hn P w,fluct_square h hn w,hm]


end Squeezing.GraphEnergy.Radial
