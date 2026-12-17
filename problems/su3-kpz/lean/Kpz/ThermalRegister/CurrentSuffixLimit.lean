import Kpz.ThermalRegister.CurrentEstimates
import Kpz.ThermalCurrent.Compose
import Kpz.ThermalState.BlockRecurrence

/-!
# Output of a half-line sweep with the register left open

The physical state in the first n sites of a long free suffix
defines a register observable. Conditioning on its first block
gives the finite-length renewal recursion without requiring
multiplicity one for the spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

variable (η : Bond d) (β : ℝ) (R : Gate α d) (Q : Mat α)

omit [Fintype α] [DecidableEq α] [NeZero d] in
lemma matrix_limit {κ : Type} {l : Filter κ} {f : κ → Mat α} {M : Mat α}
    (h : ∀ a b, Tendsto (fun i => f i a b) l (𝓝 (M a b))) : Tendsto f l (𝓝 M) :=
  tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr (h a)

omit [Fintype α] [DecidableEq α] [NeZero d] in
lemma matrix_sum {κ : Type} {f : κ → Mat α} {M : Mat α}
    (h : ∀ a b, HasSum (fun i => f i a b) (M a b)) : HasSum f M := by
  apply matrix_limit
  intro a b
  simpa only [HasSum,Matrix.sum_apply] using h a b

def probe (a b : α) (n : ℕ) : Obs d n →ₗ[ℂ] ℂ where
  toFun W := contract W (registerSweep R Q n) a b
  map_add' X Y := by rw [map_add,LinearMap.add_apply,Matrix.add_apply]
  map_smul' z X := by rw [map_smul,LinearMap.smul_apply,Matrix.smul_apply,RingHom.id_apply]

def suffix (n : ℕ) : Mat α := Matrix.of fun a b => output η β (probe R Q a b) n

def conditioned (j n : ℕ) : Mat α := Matrix.of fun a b =>
  initialOutput η β (probe R Q a b) j n

theorem suffix_tendsto (n : ℕ) :
    Tendsto (fun r => contract (marginal 0 n (freeState η β r)) (registerSweep R Q n))
      atTop (𝓝 (suffix η β R Q n)) :=
  matrix_limit fun a b => output_tendsto η β (probe R Q a b) n

theorem conditioned_tendsto (j n : ℕ) :
    Tendsto (fun r => contract (marginal 0 n (tensor (state η β j) (freeState η β r)))
      (registerSweep R Q n)) atTop (𝓝 (conditioned η β R Q j n)) :=
  matrix_limit fun a b => initialOutput_tendsto η β (probe R Q a b) j n

theorem conditioned_sum (S : Scale (Z η β)) (n : ℕ) :
    HasSum (fun j => ((law η β S).w j:ℂ) • conditioned η β R Q j n) (suffix η β R Q n) := by
  apply matrix_sum
  intro a b
  exact initialOutput_mass η β (probe R Q a b) S n

theorem conditioned_prefix {j n : ℕ} (h : n ≤ j+1) :
    conditioned η β R Q j n =
      contract (marginal 0 n (state η β j)) (registerSweep R Q n) := by
  ext a b
  exact initialOutput_prefix η β (probe R Q a b) h

variable [Nonempty α]

theorem conditioned_full (j n : ℕ) :
    conditioned η β R Q j (j+1+n) =
      channel R.Ug (state η β j) (suffix η β R Q n) := by
  apply tendsto_nhds_unique (conditioned_tendsto η β R Q j _)
  have hc := channel R.Ug (state η β j) |>.continuous_of_finiteDimensional
  refine ((hc.tendsto _).comp (suffix_tendsto η β R Q n)).congr' ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  rw [marginal_tensor _ _ hr,contract_compose]
  rfl

theorem suffix_norm (n : ℕ) : ‖suffix η β R Q n‖ ≤ ‖Q‖ := by
  refine le_of_tendsto (suffix_tendsto η β R Q n).norm ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  exact (contract_norm (marginal_nonnegative (freeState_nonnegative η β r) (by omega))
    (marginal_normalized (freeState_normalized η β r) (by omega)) _).trans (norm_spin _ _ _)

end Kpz.ThermalRegister.Response

