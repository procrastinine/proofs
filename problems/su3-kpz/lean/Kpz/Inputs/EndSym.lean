import Kpz.Inputs.EndSymDecomposition
import Kpz.Rows.Finite.Occ
import Mathlib.LinearAlgebra.Lagrange

/-!
# The endomorphisms of a symmetric power (ext:endsym)

`EA d t = End(Aux_t)`, `Aux_t = Sym^t ℂ^d`, with the Casimir `𝒞` of the conjugation action and its
eigenspaces `ℋ_j = ker(𝒞 - c_j)`, `c_j = j(j+d-1)`. The statement ext:endsym is the structure
`EndSym d t`:

* `span` — `End(Aux_t) = ℋ_0 + ⋯ + ℋ_t`;
* `irred` — each `ℋ_j` (`j ≤ t`) is irreducible under the maps `J_ab = [G_ab, ·]`;
* `dim` — `dim ℋ_j = C(j+d-1, d-1)^2 - C(j+d-2, d-1)^2`.

`Kpz.Inputs.endSym` proves it for every `d ≥ 2` and every `t`: the powers `G_1d^j` of the
highest-root operator are highest-weight vectors in `ℋ_j` (`hw_mem_Hs`, `hw_ne_zero`), and the Weyl
dimension formula gives sector dimensions whose sum is `dim End(Aux_t)`
(`Kpz.Inputs.endSym_decomposition`).
-/

noncomputable section

open Finset Matrix Kpz.Lax Polynomial

namespace Kpz.Inputs

open Kpz.CurrentBound Kpz.Rows.Finite

variable {d t : ℕ}

/-- `End(Aux_t)`. -/
abbrev EA (d t : ℕ) : Type := Matrix (SymIdx d t) (SymIdx d t) ℂ

/-- `c_j = j(j+d-1)`. -/
def cj (d j : ℕ) : ℂ := ((GlRel.cD d j : ℕ) : ℂ)

/-- The Casimir `𝒞` of the conjugation action on `End(Aux_t)`. -/
def casA (d t : ℕ) : Module.End ℂ (EA d t) := (symRep d t).casL

lemma casA_apply (Y : EA d t) : casA d t Y = (symRep d t).cas Y := rfl

/-- `ℋ_j = ker(𝒞 - c_j)`. -/
def Hs (d t j : ℕ) : Submodule ℂ (EA d t) := Module.End.eigenspace (casA d t) (cj d j)

lemma mem_Hs {j : ℕ} {Y : EA d t} : Y ∈ Hs d t j ↔ (symRep d t).cas Y = cj d j • Y :=
  Module.End.mem_eigenspace_iff

/-- **ext:endsym**: the Casimir eigenspaces `ℋ_0, …, ℋ_t` span `End(Aux_t)`, are irreducible
under the adjoint action, and have the binomial-difference dimensions. -/
structure EndSym (d t : ℕ) : Prop where
  span : ⨆ j ∈ Finset.range (t + 1), Hs d t j = ⊤
  irred : ∀ j ≤ t, ∀ W : Submodule ℂ (EA d t), W ≤ Hs d t j →
    (∀ a b : Fin d, ∀ Y ∈ W, adg (symRep d t) a b Y ∈ W) → W = ⊥ ∨ W = Hs d t j
  dim : ∀ j ≤ t, Module.finrank ℂ (Hs d t j) + ((j + d - 2).choose (d - 1)) ^ 2
    = ((j + d - 1).choose (d - 1)) ^ 2

/-! ### The eigenvalues -/

lemma cD_lt (hd : 1 ≤ d) {i j : ℕ} (h : i < j) : GlRel.cD d i < GlRel.cD d j := by
  unfold GlRel.cD
  have h1 : i + d - 1 < j + d - 1 := by omega
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; rw [zero_mul]; exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.mul_lt_mul'' h h1

lemma cj_injOn (hd : 1 ≤ d) (s : Set ℕ) : Set.InjOn (cj d) s := by
  intro i _ j _ h
  unfold cj at h
  have h' : GlRel.cD d i = GlRel.cD d j := by exact_mod_cast h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h' (cD_lt hd hij).ne
  · exact hij
  · exact absurd h' (cD_lt hd hij).ne'

lemma cj_ne (hd : 1 ≤ d) {i j : ℕ} (h : i ≠ j) : cj d i ≠ cj d j :=
  fun e => h (cj_injOn hd Set.univ trivial trivial e)

lemma star_cj (j : ℕ) : star (cj d j) = cj d j := by unfold cj; simp

/-! ### Highest-weight vectors -/

lemma pow_mem_deg (a b : Fin d) : ∀ m : ℕ, (symRep d t).g a b ^ m ∈ (symRep d t).deg m
  | 0 => by rw [pow_zero]; exact GlRel.one_mem_cent
  | m + 1 => by rw [pow_succ']; exact GlRel.g_mul_mem a b (pow_mem_deg a b m)

/-- `G_1d^j ∈ ℋ_j` (with `hw_raise`: a highest weight vector). -/
lemma hw_mem_Hs (hd : 2 ≤ d) (j : ℕ) : (symRep d t).g (i1 hd) (iD hd) ^ j ∈ Hs d t j :=
  mem_Hs.mpr (hw_cas _ hd j)

lemma hn_hw_sq (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) :
    hn ((symRep d t).g (i1 hd) (iD hd) ^ j) ^ 2
      = ((j.factorial : ℝ)) ^ 2 * (((t + j + d - 1).choose (2 * j + d - 1) : ℕ) : ℝ) :=
  hn_symG_pow_sq (i1_ne_iD hd) j hj

lemma hn_hw_pos (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) :
    0 < hn ((symRep d t).g (i1 hd) (iD hd) ^ j) ^ 2 := by
  rw [hn_hw_sq hd hj]
  have : 0 < (t + j + d - 1).choose (2 * j + d - 1) := Nat.choose_pos (by omega)
  have : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  positivity

lemma hw_ne_zero (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) : (symRep d t).g (i1 hd) (iD hd) ^ j ≠ 0 := by
  intro h
  have := hn_hw_pos (t := t) hd hj
  rw [h] at this
  simp [hn] at this

end Kpz.Inputs

open Module

namespace Kpz.Inputs

open Kpz.CurrentBound

/-- The Hilbert–Schmidt norm of the identity counts the occupation states. -/
theorem symIdx_card {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    Fintype.card (SymIdx d t) = (t+d-1).choose (d-1) := by
  have h := hn_hw_sq (t := t) hd (Nat.zero_le t)
  rw [pow_zero, hn_sq, conjTranspose_one, one_mul, Matrix.trace_one] at h
  simp only [Complex.natCast_re, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul,
    add_zero, mul_zero, zero_add] at h
  exact_mod_cast h

/-- The highest-weight sectors of `End(Sym^t ℂ^d)` span, are irreducible, and have the
binomial-difference dimensions, for all `d ≥ 2` and all `t`. -/
theorem endSym {d : ℕ} (hd : 2 ≤ d) (t : ℕ) : EndSym d t := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
  have hdim : finrank ℂ (EA (n+2) t) = ((t+n+1).choose (n+1))^2 := by
    change finrank ℂ (Matrix _ _ ℂ) = _
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, symIdx_card hd, pow_two]
    rw [show t+(n+2)-1 = t+n+1 by omega, show n+2-1 = n+1 by omega]
  have hinj : Function.Injective (fun j : Fin (t+1) => (GlRel.cD (n+2) j : ℂ)) := by
    intro i j hij
    exact Fin.ext (cj_injOn (by omega : 1 ≤ n+2) Set.univ trivial trivial hij)
  obtain ⟨htop, hdimE, hirr⟩ := endSym_decomposition n t (symRep (n+2) t)
    (fun _ hj => hw_ne_zero hd hj) hdim hinj
  refine ⟨?_, hirr, ?_⟩
  · apply top_unique
    calc ⊤ = ⨆ j : Fin (t+1), Hs (n+2) t j := htop.symm
         _ ≤ _ := iSup_le fun j => le_iSup_of_le j.val
           (le_iSup (fun _ : j.val ∈ Finset.range (t+1) => Hs (n+2) t j.val)
             (Finset.mem_range.mpr j.isLt))
  · intro j hj
    rw [show j+(n+2)-2 = j+n by omega, show n+2-1 = n+1 by omega,
      show j+(n+2)-1 = j+n+1 by omega]
    exact hdimE j hj

end Kpz.Inputs

