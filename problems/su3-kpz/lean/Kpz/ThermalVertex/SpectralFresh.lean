import Kpz.ThermalVertex.Persistence
import Kpz.ThermalRegister.SpectralGate
import Kpz.ThermalRegister.GradedBlocks
import Kpz.ThermalTransport.FreshRun

/-!
# Fresh thermal registers outside a finite set of rapidities

A supersolution at zero rapidity suffices for a rational graph gate
to forget its register along a free Gibbs interval. The finite
exceptional set can depend on the choice of register. It is common
to all temperatures and all physical Hamiltonians.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

open Kpz.ThermalRegister Filter

variable [Nonempty α] {J : Type} [Fintype J] {P : PairSpectrum A V J} {root : J} {z : ℝ → J → ℂ}

theorem spectral_lift (h : P.Labels root z) :
    Nonempty (LiftGate (fun u => (spectralGate h u).R)) := by
  obtain ⟨L⟩ := P.lift_exists h.rational
  refine ⟨⟨L.denom,fun x => Complex.I • L.num x,L.poly.smul (PolyScalar.const _),
    L.safe,fun x => ?_⟩⟩
  rw [L.clears,smul_comm]
  rfl

variable [NeZero d]

theorem spectral_absorbs (h : P.Labels root z) (Sec : LaxData.Sectors A.T)
    (m : Fin (Sec.k+1) → ℝ) (hz : m 0 = 0) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, i ≠ 0 →
      1 + ∑ j, LaxData.pjl (spectralGate h 0).R (Sec.P i) (Sec.P j) * m j ≤ m i) :
    ∀ᶠ x : ℝ in cofinite, ∃ M : ℝ, 0 < M ∧
      (spectralGate h x).Absorbs (Real.sqrt 2) (Real.log 2 / 2) M := by
  obtain ⟨L⟩ := spectral_lift h
  exact rational_absorption Sec L 0 (D := V.T) (fun x b => (spectral_rotates h x b).eq)
    m hz hm hs

theorem spectral_fresh {S : Kpz.LaxFamily.Setting N d} {A : Rep S.𝔤 α}
    {P : PairSpectrum A S.V J} (h : P.Labels root z)
    {Sec : LaxData.Sectors A.T} {M : ℝ}
    (ha : Absorbs (A := A) Sec (spectralGate h 0) M) :
    ∀ᶠ x : ℝ in cofinite, ∀ (η : Bond d) (β : ℝ), Fresh η β (spectralGate h x) := by
  obtain ⟨_,m,hz,hm,hs,_⟩ := ha
  filter_upwards [spectral_absorbs h Sec m hz hm hs] with x hx
  obtain ⟨L,hL,h⟩ := hx
  exact fun η β => fresh_of_absorbs η β h
    (half_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))) hL

end Kpz.ThermalVertex
