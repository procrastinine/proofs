import Kpz.Inputs.PieriTensor

/-!
# Pieri's rule on `Sym^s ⊗ Sym^t ⊗ ℂ^d` (ext:pieri)

`PieriRule d s t` states the two Casimir identities that lem:interchange uses (`hP1`, `hP2`, see
the structure); `Kpz.Inputs.pieri` proves them for every `d ≥ 1` and all `s, t`. The proof
identifies the symmetric powers as irreducible Lie modules, determines the allowed partitions with
Littlewood–Richardson theory, and transports both Casimir identities to the chain's matrices
(`Kpz.Inputs.concrete_pieri_identities`).
-/

noncomputable section
open Matrix Finset Polynomial

namespace Kpz.Inputs

open Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.Lax

/-! ### Pieri's rule on `Sym^s ⊗ Sym^t` -/

section Pieri

variable (d s t : ℕ)

/-- `Sym^s ℂ^d ⊗ Sym^t ℂ^d`. -/
abbrev SAB := SymIdx d s × SymIdx d t

/-- The total generators `G^A_ab ⊗ 1 + 1 ⊗ G^B_ab` of `gl(d)` on `Sym^s ⊗ Sym^t`. -/
def gTot (a b : Fin d) : Matrix (SAB d s t) (SAB d s t) ℂ :=
  auxHom (SymIdx d s) (SymIdx d t) ((symRep d s).g a b)
    + siteHom (SymIdx d s) (SymIdx d t) ((symRep d t).g a b)

/-- The total Casimir `C_tot = Σ_ab J_ab J_ba` on `Sym^s ⊗ Sym^t`. -/
def CtotM : Matrix (SAB d s t) (SAB d s t) ℂ := icCas (gTot d s t)

/-- The total Casimir `C'_tot` on `Sym^s ⊗ Sym^t ⊗ ℂ^d` (generators `J_ab ⊗ 1 + 1 ⊗ e_ab`). -/
def CtotS : Matrix (SAB d s t × Fin d) (SAB d s t × Fin d) ℂ :=
  icCas (fun a b => auxHom (SAB d s t) (Fin d) (gTot d s t a b)
    + siteHom (SAB d s t) (Fin d) (Matrix.single a b 1))

/-- **Pieri's rule** (ext:pieri), in the form used by lem:interchange.
`hP1`: `Sym^s ⊗ Sym^t = ⊕_{j ≤ min(s,t)} V_{(s+t-j,j)}` and `C_tot` acts on `V_μ` as
`Σ_i μ_i(μ_i+d+1-2i)` (`casV`), so `Π_j (C_tot - C_{(s+t-j,j)}) = 0`.
`hP2`: `V_{(s+t-l,l)} ⊗ ℂ^d = ⊕_ν V_ν` over the shapes `ν` obtained by adding one box, so
`C'_tot` is annihilated by `Π_ν (X - C_ν)` on `V_{(s+t-l,l)} ⊗ ℂ^d`, which contains the range of
`Π_{k ≠ l} (C_tot - C_{(s+t-k,k)}) ⊗ 1`. -/
structure PieriRule : Prop where
  hP1 : aeval (CtotM d s t) (nodP d (s + t) (icS s t)) = 0
  hP2 : ∀ l ∈ icS s t, aeval (CtotS d s t) (boxP d (s + t) l)
      * auxHom (SAB d s t) (Fin d) (aeval (CtotM d s t) (nodP d (s + t) ((icS s t).erase l))) = 0

end Pieri

end Kpz.Inputs

namespace Kpz.Inputs

/-- **Pieri's rule**: the two Casimir identities hold for every positive dimension and all
symmetric powers. -/
theorem pieri {d : ℕ} (hd : 1 ≤ d) (s t : ℕ) : Kpz.Inputs.PieriRule d s t := by
  obtain ⟨h₁, h₂⟩ := concrete_pieri_identities (s := s) (t := t) hd
  exact ⟨h₁, fun l _ => h₂ l⟩

end Kpz.Inputs
