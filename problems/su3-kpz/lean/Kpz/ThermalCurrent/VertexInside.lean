import Kpz.ThermalCurrent.VertexInterior
import Kpz.ThermalTransport.InsideControl

/-!
# Decay in the interior of an arbitrary product of thermal blocks

For a two-eigenvalue rational gate, the local rotation and growth of
the auxiliary variance suffice. A current for any invariant interaction
obeys this estimate, even if that interaction differs from the one used
to construct the gate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Sparse Filter

variable [NeZero d] {η : Bond d}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {F : LaxData S ι}

open scoped MatrixOrder ComplexOrder

/-- A current supported on any bond, tested in any product of invariant
states with the given block size bound. The error is linear in the length. -/
theorem inside_independent (hi : ∀ a, η.Conserves (S.V.T a))
    (h₁ : F.R1) (hk : F.κX ≠ 0) (h₈ : F.R8) (v : Fin N → ℝ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s,
      ∀ {k J l r x : ℕ}, D * ((1+J+l+k:ℕ):ℝ)^4 * Real.sqrt r ≤ s → x+2 ≤ r →
      ∀ {P : Obs d r} {L : List (Finset (Fin r))}, 0 ≤ P → ntr P = 1 →
      Difference.Independent S.V P l univ L →
      Difference.blockNorm P (((laxGate F h₁ s hs 0).TcU^[k])
        (padL d 0 r x 2 (η.jcur2 (S.V.act v)))) ≤ D * (ρ^k + (r:ℝ)/2^J) := by
  obtain ⟨K,C,θ,hK,hC,hθ,hθ',hc⟩ := controls hi h₁ hk h₈
  obtain ⟨D,ρ,hD,hρ,hρ',h⟩ :=
    independent_of_control η S.V v hK.le hC.le hθ.le hθ' 2
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  filter_upwards [hc] with s hs h₀
  exact h (ι s) (laxGate F h₁ s h₀ 0) s h₀ (hs h₀)

/-- The gate depends on the representation and the auxiliary family.
Only invariance is required of the bond defining the current and thermal state. -/
theorem inside_invariant {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (he : η.h = toCfg h) (hi : Invariant S.V h)
    (h₁ : F.R1) (hk : F.κX ≠ 0) (h₈ : F.R8) (v : Fin N → ℝ) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s, ∀ β : ℝ,
      InsideBound η β (S.V.act v) (laxGate F h₁ s hs 0) s C θ 4 := by
  obtain ⟨K,C,θ,hK,hC,hθ,hθ',hc⟩ :=
    controls (invariant_conserves_basis he hi) h₁ hk h₈
  obtain ⟨D,ρ,hD,hρ,hρ',h⟩ := inside_of_control he hi v hK.le hC.le hθ.le hθ' 2
  refine ⟨D,ρ,hD,hρ,hρ',?_⟩
  filter_upwards [hc] with s hs h₀
  exact h (ι s) (laxGate F h₁ s h₀ 0) s h₀ (hs h₀)

/-- The interior estimate in gt:lem:block(i), uniformly in the inverse temperature. -/
theorem inside_bound (he : η.h = toCfg S.h)
    (h₁ : F.R1) (hk : F.κX ≠ 0) (h₈ : F.R8) (v : Fin N → ℝ) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s, ∀ β : ℝ,
      InsideBound η β (S.V.act v) (laxGate F h₁ s hs 0) s C θ 4 :=
  inside_invariant he S.h_inv h₁ hk h₈ v

end Kpz.ThermalCurrent
