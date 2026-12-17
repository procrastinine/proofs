import Kpz.ThermalRegister.CurrentPhysical

/-!
# Nearest-neighbour response for short-root sites

The physical tests at all widths come from the same auxiliary
ladder. Both the cutoff and the packet constant may depend on
the rapidity ratio while the response constants are uniform.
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
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open Kpz.ThermalTransport Kpz.ThermalCurrent.ShortRoot
open scoped InnerProductSpace
open Endpoint

theorem ladder_responses (g : GibbsLimit η β) (T : Ladder V h₀)
    (hv : 0 < V.cT) (B : RationalSquare V)
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (hx : V.act v ≠ 0) :
    g.PhysicalResponses (V.act v) (Kpz.ThermalCurrent.weight η (V.act v) σ β) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  obtain ⟨S⟩ := scale_exists η β
  have hχ := g.susceptibility_positive (V.act v) (V.trace_act v) hx
  have hh : 0 < h₀ := by linarith [T.pos]
  obtain ⟨K,A,hK,hA,heq⟩ := Quadratic.equilibrium hv hh B he hi hy ht β S
  obtain ⟨a,C,ha,hC,hm⟩ := marked_estimates hv hh he hi hy hσ ht v β S hK.le
  obtain ⟨D,_,hex⟩ := expansions hv hh
  rw [Kpz.ThermalCurrent.weight, Complex.ofReal_mul]
  refine physical_of_pairings g T i.pos hv v (V.act v) (V.T i) (V.act_herm v) hχ _ S
    (ResponsePair.cost d D (V.act v)) (base d D) (lt_min hA ha) hC ?_
  intro α _ _ _ s P hs u hu hsmall hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  obtain ⟨ρ,H,hn,_,hρ⟩ := heq P hs u hu h₁
  obtain ⟨X,hX⟩ := generator_realized P hv B he hi hy ht g hχ u
  have hcur := (conserved_rotations P he hi u).current (CommutatorDirection.of_act V v)
  have he' := hex P hs u hu
  exact ⟨P.base u,ρ,X,hX,P.fresh hv u η β,hcur,rotate_generator P u v,H,
    H.free_limit hv hr.large hn,block_estimate P hs he' he hi β i v,
    he'.rate_bound,hm P hs u hu h₂ ρ hρ⟩

theorem generated_responses {L J : Type} [Fintype L] [Fintype J]
    {U : RootBasis V L J} {ρ θ ν τ : L → ℝ} {C : ShortRoot.Chain U ρ θ ν τ h₀}
    {T : Tower V h₀} (_hg : C.Generated T) (g : GibbsLimit η β)
    (hv : 0 < V.cT) (B : RationalSquare V)
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (hx : V.act v ≠ 0) :
    g.PhysicalResponses (V.act v) (Kpz.ThermalCurrent.weight η (V.act v) σ β) :=
  ladder_responses g (T.ladder hv) hv B he hi hy hσ ht hx

end Kpz.ThermalRegister.Response
