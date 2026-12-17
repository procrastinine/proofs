import Kpz.ThermalRegister.CurrentAbsolute

/-!
# Resolvent identity on the closed unit disk

The transformed half-line output is the unique adjoint-space
solution of the renewal equation with the transformed final-block
source. Absolute convergence justifies evaluation on the unit
circle.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N b d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin b)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}

variable [Nonempty α] {S : Scale (Z η β)}
    (hQ : Q ∈ P.isotype)
    (H : F.Equilibrium η β (law η β S) ρ)
    (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h₀ u)


def outputSeries (η : Bond d) (β : ℝ) (R : Gate α d) (Q : Mat α) (z : ℂ) :=
  ∑' n, z^n • suffix η β R Q n

def inputSeries (η : Bond d) (β : ℝ) (L : Law) (R : Gate α d) (Q : Mat α) (z : ℂ) :=
  ∑' n, z^n • incoming η β L R Q n

variable (hz : ‖z‖ ≤ 1)

omit [Nonempty α] in
lemma read_transform {X : ℕ → P.Space ρ} {Y : ℕ → Mat α} (hz : ‖z‖ ≤ 1)
    (hXY : ∀ n, H.read (X n) = Y n) (hX : Summable (fun n => ‖X n‖)) :
    H.read (∑' n, z^n • X n) = ∑' n, z^n • Y n := by
  have hu := (summable_phase hz hX).1.of_norm.hasSum.mapL H.read.toContinuousLinearMap
  exact (hu.congr_fun fun n => (show z^n • Y n = H.read (z^n • X n) by
    rw [map_smul,hXY])).tsum_eq.symm

include hQ H hN hv hr hz

theorem output_sum :
    HasSum (fun n => z^n • suffix η β F.R Q n)
      (outputSeries η β F.R Q z) :=
  (summable_phase hz (suffix_summable hQ H hN hv hr).norm).1.of_norm.hasSum

theorem output_mem :
    outputSeries η β F.R Q z ∈ P.isotype := by
  have heq := read_transform H hz (read_output hQ H)
    (lifted_suffix_bound hQ H hN hv hr).1
  rw [outputSeries,← heq]
  exact H.read_mem _

theorem output_equation :
    outputSeries η β F.R Q z -
      F.series η β (law η β S) z (outputSeries η β F.R Q z) =
        inputSeries η β (law η β S) F.R Q z := by
  have hu : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  have hd := Quadratic.cost_pos hv (law η β S)
  have hx := (lifted_source_bound hQ H).1
  have hy := (lifted_suffix_bound hQ H hN hv hr).1
  let B := H.renewal hN hv hr
  have hlin : ∀ n, IsLinearMap ℂ (B.E n) := fun n => H.linear (n-1)
  have hsol : B.Solves (liftedIncoming hQ H) (liftedSuffix hQ H) :=
    suffix_solves hQ H hN hv hr
  have heq := hsol.transform hu hd hz hlin hx
  rw [outputSeries,inputSeries,← read_transform H hz (read_output hQ H) hy,
    ← read_transform H hz (read_incoming hQ H) hx,← H.read_series hN hv hr hz,← map_sub]
  exact congrArg H.read heq

theorem output_unique (X : Mat α) (hX : X ∈ P.isotype)
    (hsol : X - F.series η β (law η β S) z X =
      inputSeries η β (law η β S) F.R Q z) :
    outputSeries η β F.R Q z = X := by
  have hY : inputSeries η β (law η β S) F.R Q z ∈ P.isotype := by
    rw [inputSeries,← read_transform H hz (read_incoming hQ H)
      (lifted_source_bound hQ H).1]
    exact H.read_mem _
  exact (H.resolvent hN hv hr hz hY).1.unique
    ⟨output_mem hQ H hN hv hr hz,output_equation hQ H hN hv hr hz⟩ ⟨hX,hsol⟩

end Kpz.ThermalRegister.Response
