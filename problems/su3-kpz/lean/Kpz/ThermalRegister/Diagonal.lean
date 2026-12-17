import Kpz.ThermalRegister.Stochastic
import Kpz.ThermalRegister.Composition
import Kpz.ThermalRegister.Survival

/-!
# The finite chain of register sectors

The transfer of an invariant block acts on diagonal tests by its
stochastic kernel. Removing all transitions into the scalar sector
does not change the result on a test that vanishes there.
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


variable (Sec)

/-- The test which vanishes on the scalar sector and is one elsewhere. -/
def active (i : Fin (Sec.k+1)) : ℝ := if i = 0 then 0 else 1

/-- Register tests diagonal in the multiplicity-free decomposition. -/
def sectorTest (f : Fin (Sec.k+1) → ℝ) : Module.End ℂ (Matrix α α ℂ) :=
  ∑ i, (f i:ℂ) • Sec.P i

theorem sectorTest_apply (f : Fin (Sec.k+1) → ℝ) (X : Matrix α α ℂ) :
    sectorTest Sec f X = ∑ i, (f i:ℂ) • Sec.P i X := by
  simp only [sectorTest, LinearMap.sum_apply, LinearMap.smul_apply]

theorem sectorTest_at (f : Fin (Sec.k+1) → ℝ) (i : Fin (Sec.k+1)) (X : Matrix α α ℂ) :
    sectorTest Sec f (Sec.P i X) = (f i:ℂ) • Sec.P i X := by
  rw [sectorTest_apply]
  exact metric_sector f X i

theorem sectorTest_injective [Nonempty α] :
    Function.Injective (sectorTest (A := A) Sec) := by
  intro f g he
  funext i
  obtain ⟨X,hX⟩ := sector_witness Sec i
  have h := LinearMap.congr_fun he (Sec.P i X)
  rw [sectorTest_at, sectorTest_at, ← sub_eq_zero, ← sub_smul] at h
  exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hX))

theorem active_test : sectorTest Sec (active (A := A) Sec) = LinearMap.id - Sec.P 0 := by
  rw [sectorTest, ← Sec.sum]
  have he (i : Fin (Sec.k+1)) : (active (A := A) Sec i:ℂ) • Sec.P i =
      Sec.P i - (if i = 0 then Sec.P i else 0) := by
    by_cases h : i = 0 <;> simp [active,h]
  simp only [he, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

variable {Sec}
variable [Nonempty α] [Nonempty ι]

theorem Symmetric.action (h : Symmetric A U P) (f : Fin (Sec.k+1) → ℝ) :
    transfer U P (sectorTest Sec f) = sectorTest Sec (run (kernel (A := A) Sec U P) f) := by
  refine LinearMap.ext fun X => ?_
  rw [← Sec.sum_apply X, map_sum, map_sum]
  have hsect (i : Fin (Sec.k+1)) := sectorTest_at Sec (run (kernel (A := A) Sec U P) f) i X
  simp only [hsect]
  refine sum_congr rfl fun i _ => ?_
  simp only [sectorTest, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    h.sector, smul_smul, run, Complex.ofReal_sum, Complex.ofReal_mul, sum_smul]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

/-- Kill a trajectory at its first arrival in the scalar sector. -/
def killed (Sec : LaxData.Sectors A.T) (U : Matrix (α × ι) (α × ι) ℂ)
    (P : Matrix ι ι ℂ) (i j : Fin (Sec.k+1)) : ℝ :=
  if j = 0 then 0 else kernel (A := A) Sec U P i j

theorem killed_nonneg (hp : 0 ≤ P) (i j : Fin (Sec.k+1)) :
    0 ≤ killed (A := A) Sec U P i j := by
  unfold killed
  split_ifs
  · exact le_rfl
  exact kernel_nonneg hp _ _

theorem Symmetric.killed_row (h : Symmetric A U P) (i : Fin (Sec.k+1)) :
    ∑ j, killed (A := A) Sec U P i j ≤ 1 := by
  rw [← h.row Sec i]
  refine sum_le_sum fun j _ => ?_
  unfold killed
  split_ifs
  · exact kernel_nonneg h.positive _ _
  exact le_rfl

theorem killed_zero (hu : Uᴴ * U = 1) (P : Matrix ι ι ℂ) (j : Fin (Sec.k+1)) :
    killed (A := A) Sec U P 0 j = 0 := by
  by_cases hj : j = 0 <;> simp [killed,hj,kernel_scalar hu P]

theorem Symmetric.kill (h : Symmetric A U P) {f : Fin (Sec.k+1) → ℝ} (hf : f 0 = 0) :
    transfer U P (sectorTest Sec f) = sectorTest Sec (run (killed (A := A) Sec U P) f) := by
  rw [h.action]
  refine congrArg _ (funext fun i => sum_congr rfl fun j _ => ?_)
  by_cases hj : j = 0 <;> simp [killed,hj,hf]

theorem Symmetric.kill_zero (h : Symmetric A U P) (f : Fin (Sec.k+1) → ℝ) :
    run (killed (A := A) Sec U P) f 0 = 0 := by
  simp [run,killed_zero h.unitary]

theorem killed_active (U : Matrix (α × ι) (α × ι) ℂ) (P : Matrix ι ι ℂ)
    (i : Fin (Sec.k+1)) :
    run (killed (A := A) Sec U P) (active (A := A) Sec) i =
    ∑ j, killed (A := A) Sec U P i j := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0 <;> simp [killed,active,hj]

end Kpz.ThermalRegister
