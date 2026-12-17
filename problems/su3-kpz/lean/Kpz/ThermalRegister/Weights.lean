import Kpz.ThermalRegister.KernelChain

/-!
# Reversible weights for the killed register chain

The square of a vertex ratio rescales the dimension of each sector.
The scalar sector is irrelevant after killing, so its ratio can be
replaced by one. The total weight is at most the squared register
dimension times the squared bound on the ratios.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


variable (Sec) [Nonempty α]

theorem dim_lower (i : Fin (Sec.k+1)) : 1 ≤ dim (A := A) Sec i := by
  have h := dim_pos (A := A) Sec i
  unfold dim at *
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h)

theorem dim_sum : ∑ i, dim (A := A) Sec i = (Fintype.card α:ℝ)^2 := by
  have ht := congrArg (LinearMap.trace ℂ (Matrix α α ℂ)) Sec.sum
  rw [map_sum, LinearMap.trace_id] at ht
  simp only [fun i => (Sec.isProj i).trace, Module.finrank_matrix,
    Module.finrank_self, mul_one] at ht
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, dim, Complex.ofReal_natCast, sq, Complex.ofReal_mul]
  exact_mod_cast ht

/-- Vertex data which make the killed register kernels reversible with
a common set of weights, for both sweep directions. -/
structure Scales (R : Gate α d) (B : ℝ) where
  D : Fin (Sec.k+1) → ℝ
  lower : ∀ i, i ≠ 0 → 1 ≤ |D i|
  upper : ∀ i, i ≠ 0 → |D i| ≤ B
  size : 1 ≤ B
  closed : starClosed (A := A) Sec
  balance : reversible (A := A) R Sec D
  skew : R.Rᴴ = -R.R

variable {Sec} {R : Gate α d} {B : ℝ}

namespace Scales
variable (C : Scales (A := A) Sec R B)

def divisor (i : Fin (Sec.k+1)) := if i = 0 then 1 else |C.D i|

theorem divisor_lower (i : Fin (Sec.k+1)) : 1 ≤ C.divisor i := by
  unfold divisor
  split_ifs with hi
  · exact le_rfl
  exact C.lower i hi

theorem divisor_upper (i : Fin (Sec.k+1)) : C.divisor i ≤ B := by
  unfold divisor
  split_ifs with hi
  · exact C.size
  exact C.upper i hi

theorem divisor_sq (i : Fin (Sec.k+1)) (hi : i ≠ 0) : C.divisor i ^ 2 = C.D i ^ 2 := by
  simp [divisor,hi]

def weight (i : Fin (Sec.k+1)) := (B / C.divisor i)^2 * dim (A := A) Sec i

theorem weight_lower (i : Fin (Sec.k+1)) : 1 ≤ C.weight i :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ((one_le_div (zero_lt_one.trans_le (C.divisor_lower i))).mpr (C.divisor_upper i)))
    (dim_lower Sec i)

theorem weight_mass : ∑ i, C.weight i ≤ (B * Fintype.card α)^2 := by
  rw [mul_pow, ← dim_sum (A := A) Sec, Finset.mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (dim_pos Sec i).le
  have hb := zero_le_one.trans C.size
  have hi := C.divisor_lower i
  exact pow_le_pow_left₀ (div_nonneg hb (zero_le_one.trans hi)) (div_le_self hb hi) _

def grading : Grading (Fin (Sec.k+1)) ((B * Fintype.card α)^2) 0 where
  g := fun _ => 0
  w := C.weight
  depth := fun _ => le_rfl
  lower := C.weight_lower
  mass := C.weight_mass
  size := one_le_pow₀ (one_le_mul_of_one_le_of_one_le C.size (by exact_mod_cast
    (Fintype.card_pos (α := α))))

theorem admissible [NeZero d] {n : ℕ} {ρ : Obs d n} (h : Symmetric A R.Ug ρ) :
    C.grading.Admissible (killed (A := A) Sec R.Ug ρ) (killed (A := A) Sec R.Ugᴴ ρ) := by
  refine ⟨killed_nonneg h.positive, h.killed_row, killed_nonneg h.positive,
    h.inverse.killed_row, fun _ _ h => False.elim (lt_irrefl 0 h), ?_⟩
  intro i j _
  by_cases hi : i = 0
  · subst i
    rw [killed_zero h.unitary]
    simp [killed]
  by_cases hj : j = 0
  · subst j
    rw [killed_zero h.inverse.unitary]
    simp [killed]
  have hdi : 0 < C.divisor i := zero_lt_one.trans_le (C.divisor_lower i)
  have hdj : 0 < C.divisor j := zero_lt_one.trans_le (C.divisor_lower j)
  have hb := C.balance.balance C.closed ρ i j
  rw [← C.divisor_sq i hi, ← C.divisor_sq j hj] at hb
  simp only [grading, weight, killed, hi, hj, ite_false]
  field_simp
  linear_combination B ^ 2 * hb

end Scales

end Kpz.ThermalRegister
