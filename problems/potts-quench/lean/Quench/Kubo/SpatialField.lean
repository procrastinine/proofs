module

public import Quench.Kubo.Polarization

/-!
# Spin fields with independent orientations on all lattice sites
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

/-- A static perturbation with one colour function at each site. -/
def spinField {C : Type*} [DecidableEq C] {n : ℕ} (g : Fin n → C → ℝ) :=
  ∑ j, Twist.site j (g j)

/-- The reading after release of the full spatially varying preparation. -/
def spatial (β t : ℝ) (f : C → ℝ) (n : ℕ) (g : Fin n → C → ℝ) (h : ℝ) :=
  released β t f n (h • spinField g)

theorem spatial_deriv (β t : ℝ) (f : C → ℝ) (g : Fin n → C → ℝ) :
    HasDerivAt (spatial β t f n g) (responseForm β t f n (spinField g)) 0 :=
  field_deriv β t f _

theorem spatial_zero (hf : ∑ i, f i = 0) (β t : ℝ) (g : Fin n → C → ℝ) :
    spatial β t f n g 0 = 0 := by
  by_cases hn : n = 0
  · simp [spatial,released,hn]
  let : NeZero n := ⟨hn⟩
  rw [spatial,zero_smul,released_eq,prepared,add_zero]
  change observe f t (heatMatrix C n β) / _ = 0
  rw [centred hf,zero_div]

variable [NeZero n] [Nontrivial C]

theorem spatial_sum (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (β t : ℝ) (g : Fin n → C → ℝ) :
    deriv (spatial β t f n g) 0 = ∑ j, spinDot f (g j) * deriv (localized β t f f n j.val) 0 := by
  rw [(spatial_deriv _ _ _ _).deriv,spinField,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (localized_deriv _ _ _ _ j).deriv,polarization hf hv]

theorem spatial_estimate (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    {β t s A ε : ℝ} {P : Fin n → ℝ}
    (h : ∀ j : Fin n, |s * deriv (localized β t f f n j.val) 0 / A - P j| ≤ ε)
    (g : Fin n → C → ℝ) :
    |s * deriv (spatial β t f n g) 0 / A - ∑ j, spinDot f (g j) * P j| ≤
      ε * ∑ j, |spinDot f (g j)| := by
  rw [spatial_sum hf hv,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_left_comm, mul_div_assoc,← mul_sub,abs_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

end Quench.Potts.Kubo
end
