import Kpz.LaxFamily.Defs

/-!
# Fresh registers for every two-eigenvalue Lax family: statements

This file imports only `Kpz.LaxFamily.Defs` (itself Mathlib-only).

For one auxiliary representation `Aux = ℂ^α` with `Z = κ_X X + c`, `Z² = W_s` (R1), and the gate
`R = R(0) = iZ/√W_s`, the map of (R7) is
`Φ(Y) = τ_site(R^*(1 ⊗ Y)R) = (κ/(W_s c_V)) Σ_e τ_V(D^e Y) T^e` for traceless `Y`, with
`κ = ½ κ_X² c_V C_adj`. This is the formula of lem:wedge-fresh for an arbitrary family:
it follows from (R1) alone, because `R^*(1 ⊗ Y)R = Y - ½W_s^{-1}[Z,[Z,1 ⊗ Y]]` and
`τ_site[X,[X,1 ⊗ Y]] = Σ_{b,c} [T^b,T^c] τ_V(D^b[D^c,Y])` is linear in the `T^e`. By Bessel's
inequality for the orthogonal family `D^e` its squared norm is at most `p_s = κ²γ_s/W_s²`
(`γ_s = c_Aux/c_V`), the value of lem:fresh (permutation chain, the permutation-chain example after def:lax-family) and of lem:wedge-fresh.
Consequently (R7) of def:lax-family is implied by (R1) and (R8).
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Kpz.LaxFamily

/-- **The fresh-register map of a two-eigenvalue Lax family** (lem:wedge-fresh, for an
arbitrary family). For `Z = κ_X X + c` with `Z² = W_s > 0` and traceless `Y`,
`τ_site(R(0)^*(1 ⊗ Y)R(0)) = (κ_X² C_adj/(2W_s)) Σ_e τ_V(D^e Y) T^e` (`= (κ/(W_s c_V)) Σ_e …`),
and its squared norm is at most `κ²γ/W_s² · τ(Y^*Y)` with `κ = ½ κ_X² c_V C_adj`,
`γ = c_Aux/c_V`. -/
def LfFresh : Prop :=
  ∀ (N n : ℕ) (S : Setting N n) (α : Type) [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)
    (κX c Ws : ℝ), 0 < Ws → Zof A κX c * Zof A κX c = (Ws : ℂ) • 1 →
    ∀ Y : Matrix (Fin n) (Fin n) ℂ, trace Y = 0 →
      trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * Rof A κX c Ws 0)
          = ((κX ^ 2 * S.𝔤.Cadj / (2 * Ws) : ℝ) : ℂ) • ∑ e, ntr (S.V.T e * Y) • A.T e ∧
        (ntr ((trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * Rof A κX c Ws 0))ᴴ
            * trR ((Rof A κX c Ws 0)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * Rof A κX c Ws 0))).re
          ≤ (κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2) ^ 2 * (A.cT / S.V.cT) / Ws ^ 2
            * (ntr (Yᴴ * Y)).re

/-- **(R7) follows from (R1) and (R8)** (def:lax-family): for every Lax data
satisfying (R1) and (R8), (R7) holds, with `p_s = κ²γ_s/W_s² = O(s^{-2})`. -/
def LfFreshR7 : Prop :=
  ∀ (N n : ℕ) (S : Setting N n) (ι : ℕ → Type) [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (F : LaxData S ι), F.R1 → F.R8 → F.R7

end Kpz.LaxFamily
