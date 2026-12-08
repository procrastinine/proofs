import Kpz.Rows.Base
import Kpz.Rows.Row

/-!
# The rows of the permutation chain

The rows `T_{s,u}` of the permutation chain (eq:row-def, lem:row-basic) are the rows of the
Lax gate `R_s(u) = (u + iZ_s)/√(u² + W_s)` on `Aux_s ⊗ ℂ^d`, `Aux_s = Sym^s ℂ^d`, with `Z_s`
built from the generators of the symmetric power and the site matrix units. The rows of every
unitary gate are constructed in `Kpz/Rows/Gate.lean` and
`Kpz/Rows/Row.lean`; this file provides the gate.

* `R1 s u`: the one-site Lax operator, unitary (`R1_unitary`).
* `symGate s u : Gate (SymIdx d s) d`: the gate `R_s(u)`. Its gates, gate products, transfer
  maps, finite channels and rows are `(symGate s u).Rg`, `.Ug`, `.chn`, `.TcU`, `.TcA`, `.Tb`,
  `.coef`, `.Trow`, `.TrowA`, `.Tf`.
* `Rg_eq_Rop`: the gate at site `j` is `Kpz.Lax`'s frame operator `R_j(u)`; at zero rapidity the
  gate product and the finite channel are `Kpz.Lax`'s `UG univ` and `Tc univ` (`Ug_zero`,
  `TcU_zero`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound

variable {d s : ℕ} [NeZero d]

/-! ### The one-site model `Aux_s ⊗ ℂ^d` -/

/-- `Aux_s ⊗ ℂ^d`. -/
abbrev One1 (d s : ℕ) := SymIdx d s × Fin d

/-- The auxiliary generators on `Aux_s ⊗ ℂ^d`. -/
def L1 : GlRel (Matrix (One1 d s) (One1 d s) ℂ) d s := (symRep d s).map (auxHom _ _)

/-- The site matrix units on `Aux_s ⊗ ℂ^d`. -/
def U1 : MU (Matrix (One1 d s) (One1 d s) ℂ) (Fin d) := (stdMU (Fin d)).map (siteHom _ _)

lemma L1_g (a b : Fin d) : (L1 (d := d) (s := s)).g a b = auxHom _ _ (symG a b) := rfl

lemma U1_E (a b : Fin d) :
    (U1 (d := d) (s := s)).E a b = siteHom (SymIdx d s) (Fin d) (Matrix.single a b 1) := rfl

lemma L1_star : StarG (L1 (d := d) (s := s)) := by
  intro a b
  rw [L1_g, L1_g, star_auxHom, ← symRep_g, symRep_star, symRep_g]

lemma U1_star : StarU (U1 (d := d) (s := s)) := by
  intro a b
  rw [U1_E, U1_E, star_siteHom, conjTranspose_single_one]

lemma L1_comm : CommU (L1 (d := d) (s := s)) U1 := by
  intro a b x y
  rw [L1_g, U1_E]; exact aux_site_comm _ _

variable (s) in
/-- The one-site Lax operator `R(u)` on `Aux_s ⊗ ℂ^d`. -/
def R1 (u : ℝ) : Matrix (One1 d s) (One1 d s) ℂ := Rop (L1 (d := d) (s := s)) U1 u

lemma R1_unitary (u : ℝ) : (R1 s u (d := d))ᴴ * R1 s u = 1 ∧ R1 s u (d := d) * (R1 s u)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact ⟨star_R_mul_R L1_star U1_star L1_comm u, R_mul_star_R L1_star U1_star L1_comm u⟩

variable (s) in
/-- **The Lax gate `R_s(u)`** on `Aux_s ⊗ ℂ^d` (def:lax-family (R1) for the permutation chain). -/
def symGate (u : ℝ) : Gate (SymIdx d s) d := ⟨R1 s u, (R1_unitary u).1, (R1_unitary u).2⟩

@[simp] lemma symGate_R (u : ℝ) : (symGate (d := d) s u).R = R1 s u := rfl

variable {r : ℕ}

/-- The gate at site `j` is the frame operator `R_j(u)` of `Kpz.Lax` (frame `Fc`). -/
lemma Rg_eq_Rop (j : Fin r) (u : ℝ) :
    (symGate (d := d) s u).Rg j = Rop (Lc d s r) ((Fc d s r).U j) u := by
  show thA j (R1 s u) = _
  unfold R1
  rw [map_Rop]
  refine Rop_congr (fun a b => ?_) (fun a b => ?_) u
  · rw [GlRel.map_g, L1_g, thA_aux, Fc_L_g]
  · rw [MU.map_E, U1_E, thA_site, Fc_U_E]; rfl

lemma Rg_fun_eq_Rop (u : ℝ) :
    (symGate (d := d) s u).Rg (r := r) = fun j => Rop (Lc d s r) ((Fc d s r).U j) u :=
  funext fun j => Rg_eq_Rop j u

lemma Ucomm_of_commute {k : ℕ} (hk : k < r) {x : Matrix (Big d s r) (Big d s r) ℂ}
    (h : ∀ a b, Commute (siteHom (SymIdx d s) (Cfg d r) (loc ⟨k, hk⟩ (eu a b))) x) :
    ((Fc d s r).U ⟨k, hk⟩).Comm x := by
  intro a b; rw [Fc_U_E]; exact (h a b).eq.symm

/-- At zero rapidity the gate product is `Kpz.Lax`'s `U_I` (`UG univ`). -/
lemma Ug_zero : (symGate s 0).Ug = UG (d := d) (s := s) (r := r) Finset.univ := by
  unfold Gate.Ug UG Frame.Ul
  rw [Rg_fun_eq_Rop, List.filter_eq_self.2 (fun _ _ => by simp)]
  rfl

/-- At zero rapidity `𝒯_I` is `Kpz.Lax`'s channel `Tc univ`. -/
theorem TcU_zero (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s 0).TcU Y = Tc (s := s) Finset.univ Y := by
  unfold Gate.TcU Tc; rw [Ug_zero]

end Kpz.Rows
