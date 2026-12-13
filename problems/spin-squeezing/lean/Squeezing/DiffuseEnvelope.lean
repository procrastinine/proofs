module

public import Squeezing.DiffuseCentered

@[expose] public section

/-!
# A common exponential bound for contrast and shear errors
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

def exponent (k : ℕ) (J L : ℝ) := 3 * speed (max k 2) (J+L) + 2
def prefactor (L : ℝ) := 8000 * (4+L)
def major (k : ℕ) (J L t : ℝ) := prefactor L * Real.exp (exponent k J L * |t|)

theorem exponent_pos (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) : 0 < exponent k J L := by
  unfold exponent
  have hv := speed_pos (max k 2) (add_nonneg hj hl)
  positivity

theorem major_pos (k : ℕ) (J t : ℝ) (hl : 0 ≤ L) : 0 < major k J L t := by
  unfold major prefactor
  positivity

theorem major_mono (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) {s t : ℝ} (h : |s| ≤ |t|) :
    major k J L s ≤ major k J L t := by
  have he := exponent_pos k hj hl
  unfold major prefactor
  gcongr

theorem growth_one (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) (t : ℝ) : 1 ≤ growth k J L t := by
  unfold growth bound
  have hh := Real.one_le_exp_iff.mpr (mul_nonneg (speed_pos (max k 2) (add_nonneg hj hl))
    (abs_nonneg t))
  linarith only [hh]

theorem coefficient_growth {g : ℝ} (hl : 0 ≤ L) (hg : 1 ≤ g) (t : ℝ) :
    coefficient L t g ≤ (4+L) * g^3 * Real.exp |t| := by
  have h₁ : g ≤ g^3 := le_self_pow₀ hg (by decide)
  have h₂ : g^2 ≤ g^3 := pow_le_pow_right₀ hg (by decide)
  have h₃ : 1 ≤ Real.exp |t| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have h₄ : |t| ≤ Real.exp |t| := by linarith only [Real.add_one_le_exp |t|]
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ g^3 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ L*g^3 by positivity)
  unfold coefficient
  linarith only [h₁,h₂,h₅,h₆]

theorem envelope (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) {s t : ℝ} (hs : |s| ≤ |t|) :
    coefficient L s (growth k J L s) ≤
      (4+L) * growth k J L t ^3 * Real.exp |t| := by
  refine (coefficient_growth hl (growth_one k hj hl s) s).trans ?_
  have hh := growth_pos k J L s
  have ht := growth_pos k J L t
  gcongr
  exact growth_mono _ hj hl hs

theorem integrate_envelope (k : ℕ) (J t : ℝ) (hl : 0 ≤ L) :
    (4+L) * growth k J L t ^3 * Real.exp |t| * |t| ≤ major k J L t := by
  have ht : |t| ≤ Real.exp |t| := by linarith only [Real.add_one_le_exp |t|]
  have hg := growth_pos k J L t
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  unfold growth bound major prefactor exponent
  rw [mul_pow,←Real.exp_nat_mul,
    show (3 * speed (max k 2) (J+L)+2) * |t| =
      (↑(3:ℕ):ℝ)*(speed (max k 2) (J+L) * |t|) + |t| + |t| by push_cast;ring,
    Real.exp_add,Real.exp_add]
  ring

theorem major_contrast (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) (t : ℝ) :
    |t| * growth k J L t ^2 ≤ major k J L t := by
  have hg := growth_pos k J L t
  have he : growth k J L t ^2 ≤ coefficient L t (growth k J L t) := by
    unfold coefficient
    rw [sq (growth k J L t)]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (he.trans (envelope k hj hl le_rfl)) (abs_nonneg _)).trans
    (integrate_envelope _ _ _ hl)

end Squeezing.DiffuseSpin
