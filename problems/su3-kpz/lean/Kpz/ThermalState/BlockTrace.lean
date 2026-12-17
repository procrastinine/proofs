import Kpz.ThermalState.BlockStep
import Kpz.ThermalState.Invariance

/-!
# Scalar renewal equation and the states of individual blocks

Taking the normalized trace of the matrix identity separates the
two factors at every cut. The single-block trace is strictly positive.
After normalization the block density still commutes with every
on-site symmetry of the microscopic interaction.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows

variable (η : Bond d) (β : ℝ)

/-- The normalized free partition function with the empty value included. -/
def Z : ℕ → ℝ
  | 0 => 1
  | k+1 => normalizer (η.HZ 0 (k+1)) β

@[simp] theorem Z_zero : Z η β 0 = 1 := rfl

theorem Z_pos : ∀ k, 0 < Z η β k
  | 0 => zero_lt_one
  | k+1 => by
    rw [Z, HZ_bonds]
    exact normalizer_pos (bondEnergy_herm η univ) β

theorem coe_Z (k : ℕ) :
    (Z η β (k+1) : ℂ) = ntr (weight (η.HZ 0 (k+1)) β) := by
  rw [Z, HZ_bonds]
  exact coe_normalizer (bondEnergy_herm η univ) β

/-- Trace of the signed positive interval matrix on `k+1` sites. -/
def mass (k : ℕ) := (ntr (single η β k)).re

theorem mass_pos (k : ℕ) : 0 < mass η β k := by
  have ht := ((single_pos η β k).trace_pos)
  have hd : 0 < (Fintype.card (Cfg d (k+1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mass, ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr hd) (Complex.pos_iff.mp ht).1

theorem coe_mass (k : ℕ) : (mass η β k : ℂ) = ntr (single η β k) := by
  have ht := (single_pos η β k).trace_pos
  unfold mass
  apply ofReal_re_of_nonneg
  rw [ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩) ht.le

@[simp] theorem mass_zero : mass η β 0 = 1 := by rw [mass, one_site, ntr_one, Complex.one_re]

/-- Block state density relative to normalized trace. -/
def state (k : ℕ) := (mass η β k)⁻¹ • single η β k

theorem state_normalized (k : ℕ) : ntr (state η β k) = 1 := by
  have hn := Complex.ofReal_ne_zero.mpr (mass_pos η β k).ne'
  rw [state, ← Complex.coe_smul, ntr_smul, Complex.ofReal_inv, ← coe_mass,
    inv_mul_cancel₀ hn]

theorem state_positive (k : ℕ) : 0 ≤ state η β k :=
  smul_nonneg (inv_nonneg.mpr (mass_pos η β k).le)
    (Matrix.isStrictlyPositive_iff_posDef.mpr (single_pos η β k)).nonneg

theorem state_singleton : state η β 0 = 1 := by
  rw [state, mass_zero, inv_one, one_smul, one_site]

theorem state_invariant {q : One d} (hc : η.Conserves q) (k : ℕ) :
    Commute (state η β k) (∑ i : Fin (k+1), loc i q) := by
  unfold state single density signedSum
  refine (Commute.sum_left _ _ _ fun S _ => (commute_weight _ β ?_).smul_left _).smul_left _
  exact Commute.sum_left _ _ _ fun i _ => η.bondF_comm_total hc _ _ _

theorem prefix_mass {j : ℕ} (hj : j ≤ n) :
    ntr (density η β n (activity η β) j) = mass η β j := by
  rw [← pad_single η β n hj, ntr_pad (by omega), coe_mass]

theorem tail_mass {j : ℕ} (hj : j < n) : ntr (tailWeight η β n j) = Z η β (n-j) := by
  let k := n-j-1
  have he : j+1+k = n := by unfold k; omega
  have hs : j+1+(k+1) ≤ n+1 := by omega
  rw [← pad_tail η β n he, ntr_pad hs, show n-j = k+1 by omega, coe_Z]

/-- The scalar recursion obtained from the first positive block. -/
theorem trace_decompose (n : ℕ) :
    Z η β (n+1) = mass η β n + activity η β * ∑ j ∈ range n, mass η β j * Z η β (n-j) := by
  apply Complex.ofReal_injective
  rw [coe_Z, decompose, ntr_add, ← Complex.coe_smul, ntr_smul, ntr_sum, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum, coe_mass]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [ntr_separate (density_before η β n _ j) (tail_after η β n j),
    prefix_mass η β h.le, tail_mass η β h, Complex.ofReal_mul]

end Kpz.ThermalState.Block
