import Kpz.LaxFamily.WedgeDefs

/-!
# The Lax-family statements with existence of the settings

`PermLaxFamily` (`Kpz.LaxFamily.Defs`) and `WedgeLaxFamily` (`Kpz.LaxFamily.WedgeDefs`) quantify
over settings whose site carries the defining representation of `SU(d)` (or its exterior powers).
The statements below assert in addition that such settings exist. For every `d ≥ 2` (and
`1 ≤ a ≤ d - 1`) there is a setting with `N = d² - 1` generators, the defining representation
(`IsDefiningSU`, resp. `IsDefiningRep`) and the bond of the permutation-chain example after def:lax-family (resp. eq:wedge-bond); it has a
nonzero real diagonal charge; and every nonzero real charge admits the Lax family with the
constants of `PermLaxFamily` (resp. `WedgeLaxFamily`).

This file imports only `Kpz.LaxFamily.WedgeDefs` (definitions over Mathlib).
-/

noncomputable section

namespace Kpz.LaxFamily

/-- **The permutation chain is a two-eigenvalue Lax family; the setting exists** (the permutation-chain example after def:lax-family). For
every `d ≥ 2` there is a setting `S` with `N = d² - 1` generators whose site is the defining
representation of `SU(d)` on `ℂ^d` (`IsDefiningSU S`) with the swap bond `h = P`. It has a nonzero
real charge `y` with `q = π_V(y)` diagonal, and every nonzero real charge admits a two-eigenvalue
Lax family with `dim Aux_s = C(s+d-1, d-1)`, `κ_X = 2`, `c_s = s/d - (s-1)/2`, `W_s = (s+1)²/4`,
`κ = 1` and `γ_s = s(s+d)/(d+1)`. -/
def PermLaxFamilyExists : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ S : Setting (d ^ 2 - 1) d, IsDefiningSU S ∧ S.h = swapM ∧
    (∃ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 ∧ ∀ x x', x ≠ x' → S.V.act y x x' = 0) ∧
    ∀ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 →
    ∃ (ι : ℕ → Type) (_ : ∀ s, Fintype (ι s)) (_ : ∀ s, DecidableEq (ι s)) (F : LaxData S ι),
      IsLaxFamily y F ∧
      (∀ s, Fintype.card (ι s) = (s + d - 1).choose (d - 1)) ∧
      F.κX = 2 ∧ (∀ s, F.c s = (s : ℝ) / d - ((s : ℝ) - 1) / 2) ∧
      (∀ s, F.W s = ((s : ℝ) + 1) ^ 2 / 4) ∧ F.κ = 1 ∧
      ∀ s, F.γ s = (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1)

/-- **Exterior-power sites; the setting exists** (thm:wedge). For every `1 ≤ a ≤ d - 1`
there is a setting `S` with `N = d² - 1` generators whose site is `V = ∧^a ℂ^d` (`n = C(d, a)`,
identified with the basis `e_I`, `|I| = a`, by a bijection `w`), with `D^b = π_V(t^b)` for the
defining representation `D` of `SU(d)` (`IsDefiningRep D`) and the bond `h^{(a)}` of
eq:wedge-bond. It has a nonzero real charge `y` with `π(y)` diagonal on `ℂ^d`, and every nonzero
real charge admits the two-eigenvalue Lax family of `WedgeLaxFamily`: `dim Aux_s = C(s+d-1, d-1)`,
`κ_X = 2`, `c_s = sa/d - (s-a)/2`, `W_s = (s+a)²/4`, `κ = κ_a = a(d-a)/(d-1)` and
`γ_s = s(s+d)/((d+1)κ_a)`. -/
def WedgeLaxFamilyExists : Prop :=
  ∀ d a : ℕ, 1 ≤ a → a + 1 ≤ d →
    ∃ (S : Setting (d ^ 2 - 1) (d.choose a)) (D : Rep S.𝔤 (Fin d))
      (w : Fin (d.choose a) ≃ WIdx d a),
      IsDefiningRep D ∧ (∀ b, S.V.T b = wedgeOf w (D.T b)) ∧ S.h = wedgeBond w ∧
      (∃ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 ∧ ∀ x x', x ≠ x' → D.act y x x' = 0) ∧
      ∀ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 →
      ∃ (ι : ℕ → Type) (_ : ∀ s, Fintype (ι s)) (_ : ∀ s, DecidableEq (ι s))
        (F : LaxData S ι),
        IsLaxFamily y F ∧
        (∀ s, Fintype.card (ι s) = (s + d - 1).choose (d - 1)) ∧
        F.κX = 2 ∧ (∀ s, F.c s = (s : ℝ) * a / d - ((s : ℝ) - a) / 2) ∧
        (∀ s, F.W s = ((s : ℝ) + a) ^ 2 / 4) ∧
        F.κ = (a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1) ∧
        ∀ s, F.γ s
          = (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * ((a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1)))

end Kpz.LaxFamily
