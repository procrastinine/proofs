module

public import Quench.Potts.Columns.BlockMultiple
public import Quench.Kubo.TiltCenter

/-!
# Detector bounds at fixed nonzero field from two small-volume partition tests
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

variable [Nonempty C] {k m : ℕ} {f g : C → ℝ} {r b t h F R M K : ℝ}

theorem X_field_zero (β : ℝ) (g : C → ℝ) (n : ℕ) :
    X β (field β 0 g) n = exponent C n β := by
  rw [X_field,zero_smul,smul_zero,map_zero,add_zero]

theorem Z_field_zero (β : ℝ) (g : C → ℝ) (n : ℕ) :
    Z β (field β 0 g) n = ring C (bulkEnergy C) β n := by
  rw [Z,X_field_zero,massTrace,exponent,← embed_exp,embed_trace,Complex.ofReal_re]
  rfl

theorem X_field_double (β h : ℝ) (g : C → ℝ) (n : ℕ) :
    X β (field β (2*h) g) n = exponent C n β +
      (2:ℝ) • embed (Ω n) (β • (h • spinField (fun _ => g))) := by
  rw [X_field,← smul_smul,smul_comm β (2:ℝ),map_smul]

theorem RealTest.doubled [NeZero m] (he : RealTest β (field β h g) n r)
    (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k) (hm : m = k*n)
    (hr : 0 ≤ r) (hK : 0 < K) (hM : 0 < M)
    (h₀ : (1+r) * Z β (field β 0 g) n ≤ K * Z β (field β h g) n)
    (h₂ : (1+r) * Z β (field β (2*h) g) n ≤ K * Z β (field β h g) n)
    (hd : Moment β (field β 0 g) b t f m M R) :
    Moment β (field β h g) b t f m ((M+1)*K^(2*k)) (R/2) := by
  have h₃ := he.compare hβ hn (show 0 < 2*k by omega) hr h₀
  have h₄ := he.compare hβ hn (show 0 < 2*k by omega) hr h₂
  rw [show 2*k*n = m+m by rw [hm,Nat.mul_assoc];omega] at h₃ h₄
  rw [Moment,X_field_zero] at hd
  rw [Moment,X_field]
  have hp := Z_pos β (field β h g) (m+m)
  refine hd.recenter (by positivity) ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) h₃ (Z_pos _ _ _).le (by positivity)
  · rw [← X_field_double]
    refine ⟨X_hermitian _ _ _,h₄.trans ?_⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The moment may grow with volume. At ratio one half, a loss
of a factor four per block still gives geometric convergence. -/
theorem expense_half (R M : ℝ) (k : ℕ) :
    expense R ((M+1)*2^(2*k)) (1/2) k =
      (4 * Real.sqrt (2*(Real.exp R*(M+1))) / (R/2)) * (1/2)^k := by
  unfold expense
  rw [← mul_assoc (Real.exp R), ← mul_assoc 2, Nat.mul_comm 2 k,
    pow_mul (2:ℝ),Real.sqrt_mul' _ (by positivity),Real.sqrt_sq (by positivity),
    pow_mul (1/2:ℝ),one_div,inv_pow]
  field_simp

end Quench.Potts.Spatial.Slab
end
