import Kpz.ThermalRegister.CurrentIncoming
import Kpz.ThermalTransport.Rotations
import Kpz.ThermalRegister.PhysicalEstimates

/-!
# The suffix recursion in the full adjoint space

Each finite sweep is covariant for all physical states invariant
under total spin. This preserves every adjoint copy collectively
and passes to the limit as the free suffix tends to infinity.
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


lemma generator_mem (P : Quadratic V α s h₀) (v : Fin N → ℝ) :
    generator P v ∈ P.isotype :=
  P.isotype.sum_mem fun a _ => P.isotype.smul_mem _ (P.spin_mem a)

open Kpz.ThermalTransport

lemma channel_symmetric (hc : ∀ a, η.Conserves (F.U a)) (hw : RotationInvariant η F.R W) :
    P.MapsSpin P.T (channel F.R.Ug W) := by
  intro a X
  have hg (b : Fin N) := sweep_commutes (R:=F.R) (Q:=P.T b) (q:=F.U b)
    (F.rotate b) n
  rw [channel,LinearMap.comp_apply,LinearMap.comp_apply,vcj_adM (D:=fun b => sumSpin (F.U b) n)
    F.R.Ug_unitary.1 F.R.Ug_unitary.2 (fun b => (hg b).eq)]
  exact contract_ad _ _ _ (hw _ _ (hc a) (F.rotate a))

variable (hc : ∀ a, η.Conserves (F.U a)) (hQ : Q ∈ P.isotype)
include hQ

include hc in
theorem suffix_mem (β : ℝ) (n : ℕ) :
    suffix η β F.R Q n ∈ P.isotype := by
  refine P.isotype.isClosed_of_finiteDimensional.mem_of_tendsto
    (suffix_tendsto η β F.R Q n) ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  have hm := (RotationInvariant.free η F.R β r).marginal (by omega : 0+n ≤ r)
  exact (channel_symmetric hc hm).preserves hQ

variable [Nonempty α]

include hc in
theorem incoming_mem (β : ℝ) (L : Law) (n : ℕ) :
    incoming η β L F.R Q n ∈ P.isotype := by
  refine P.isotype.isClosed_of_finiteDimensional.mem_of_tendsto
    (incoming_sum η β L F.R Q n) ?_
  refine Eventually.of_forall fun S => P.isotype.sum_mem fun j _ => P.isotype.smul_mem _ ?_
  have hw : RotationInvariant η F.R (state η β (j+n)) := fun _ _ h _ =>
    state_invariant η β h _
  exact (channel_symmetric hc (hw.marginal (by omega : 0+n ≤ j+n+1))).preserves hQ

variable {S : Scale (Z η β)}
    (H : F.Equilibrium η β (law η β S) ρ)

theorem suffix_solves (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h₀ u) :
    (H.renewal hN hv hr).Solves
      (fun n => P.realize H.bounds ⟨_,incoming_mem H.conserved hQ β (law η β S) n⟩)
      (fun n => P.realize H.bounds ⟨_,suffix_mem H.conserved hQ β n⟩) := by
  intro n
  apply H.read_inj
  rw [map_add,map_sum]
  simp only [map_smul,H.read_repr]
  change suffix η β F.R Q n = incoming η β (law η β S) F.R Q n +
    ∑ j ∈ range (n+1), ((law η β S).physicalWeight (n-j):ℂ) • H.read (H.E (n-j-1)
      (P.realize H.bounds ⟨_,suffix_mem H.conserved hQ β j⟩))
  simp only [H.read_E,H.read_repr]
  exact suffix_recursion η β F.R Q S n

end Kpz.ThermalRegister.Response
