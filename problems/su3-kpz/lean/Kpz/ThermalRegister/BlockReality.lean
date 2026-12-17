import Kpz.ThermalRegister.Twisted
import Kpz.ThermalState.MarkInvariant

/-!
# Reality of interacting thermal blocks

Every Hamiltonian obtained by deleting bonds has the same conjugation
symmetry. Since the renewal expansion has real coefficients, even a
conditioned block crossing a marked bond inherits this symmetry.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Kpz.Experiment Kpz.Singlet

variable {d n m N : ℕ} [NeZero d] {η : Bond d} {θ : Matrix (Fin d) (Fin d) ℂ}
variable (hu : θ * θᴴ = 1) (hh : twist (tp θ) η.h = η.h)

include hu hh in
theorem twist_pad_state {o : ℕ} (h : o+(m+1) ≤ n+1) (β : ℝ) :
    twist (tp θ) (padL d 0 (n+1) o (m+1) (state η β m)) =
      padL d 0 (n+1) o (m+1) (state η β m) := by
  have hs (b : Finset (Fin m)) :
      twist (tp θ) (padL d 0 (n+1) o (m+1) (bondEnergy η b)) =
        padL d 0 (n+1) o (m+1) (bondEnergy η b) := by
    simp only [bondEnergy, map_sum, pad_bond η h]
    refine sum_congr rfl fun i _ => ?_
    rw [Bond.bondF, dite_eq_left (by omega), sub_zero, ← Int.natCast_add,
      Int.toNat_natCast, twist_pad_two hu (by omega), hh]
  simp only [state, Block.single, density, signedSum, raw, map_sum, ← Complex.coe_smul,
    map_smul, twist_smul, Complex.star_def, Complex.conj_ofReal, pad_weight h, twist_weight (tp_unitary hu), hs]

include hu hh in
theorem twist_state (β : ℝ) (j : ℕ) : twist (tp θ) (state η β j) = state η β j := by
  simpa only [padL_self] using
    twist_pad_state hu hh (m := j) (n := j) (o := 0) (by omega) β

include hu hh in
theorem twist_mark (β : ℝ) (b : Mark) :
    twist (tp θ) (Mark.matrix η β b) = Mark.matrix η β b := by
  have heq (P : Segment d) (hp : twist (tp θ) P.mat = P.mat) {r : ℕ} (h : P.len = r) :
      twist (tp θ) (P.atLength r) = P.atLength r := by
    subst r
    simpa [Segment.atLength] using hp
  refine heq _ ?_ (Mark.length η β b)
  rcases b with ⟨i,j⟩|⟨i,j⟩
  · exact twist_state hu hh β _
  · change twist (tp θ : Obs d ((i+1)+(j+1))) (Block.tensor (state η β i) (state η β j)) =
      Block.tensor (state η β i) (state η β j)
    rw [Block.tensor, twist_mul (tp_unitary hu)]
    exact congrArg₂ (· * ·)
      (twist_pad_state hu hh (n := i+1+j) (m := i) (o := 0) (by omega) β)
      (twist_pad_state hu hh (n := i+1+j) (m := j) (o := i+1) le_rfl β)

include hu hh in
theorem twist_current {q : One d} (hq : twist θ q = q) {o : ℕ} (h : o+2 ≤ n) :
    twist (tp θ) (padL d 0 n o 2 (η.jcur2 q)) = -padL d 0 n o 2 (η.jcur2 q) := by
  rw [twist_pad_two hu h, Bond.jcur2, twist_smul, Complex.star_def, Complex.conj_I,
    neg_smul, map_sub, twist_mul (tp_unitary hu), twist_mul (tp_unitary hu), hh,
    twist_loc hu, hq, map_neg]

variable {S : Setting N d} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  {F : LaxData S ι} {y : Fin N → ℝ}

/-- The physical conjugation and its compatible auxiliary conjugations
as supplied by the reality hypothesis of the local Lax family. -/
theorem reality (he : η.h = toCfg S.h) (hr : F.R6 y) :
    ∃ θ : One d, θ * θᴴ = 1 ∧ twist (tp θ) η.h = η.h ∧ twist θ (S.V.act y) = S.V.act y ∧
    ∀ s, 1 ≤ s → ∃ V : Matrix (ι s) (ι s) ℂ, V * Vᴴ = 1 ∧ Vᵀ = V ∧
      twist (V ⊗ₖ θ) (F.Z s) = F.Z s ∧ twist (V ⊗ₖ θ) (F.R s 0) = -F.R s 0 := by
  obtain ⟨u, hU, r, H, hreal, hoff, _, hy, hV⟩ := hr
  refine ⟨uᴴ * cj u, theta_unitary hU, ?_, ?_, ?_⟩
  · have hhr : cj ((u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ) = (u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ := by
      ext i i'
      rw [cj_apply, Complex.star_def]
      exact Complex.conj_eq_iff_im.2 (hreal i i')
    have hθθ : (uᴴ * cj u) ⊗ₖ (uᴴ * cj u) = (u ⊗ₖ u)ᴴ * cj (u ⊗ₖ u) := by
      rw [conjTranspose_kron, cj_kron, mul_kronecker_mul]
    rw [he, twist_apply, tp_two, cj_toCfg, toCfg_conjTranspose, ← toCfg_mul, ← toCfg_mul,
      hθθ, conj_cj_of_real (unitary_prod hU hU) hhr]
  · have hqd : (u * S.V.act y * uᴴ).IsDiag := isDiag_span hoff hy
    have hqh : (u * S.V.act y * uᴴ)ᴴ = u * S.V.act y * uᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S.V.act_herm,
        Matrix.mul_assoc]
    exact conj_cj_of_real hU (cj_of_herm_diag hqh hqd)
  · intro s hs
    obtain ⟨V,hv,hvt,hz⟩ := hV s hs
    refine ⟨V,hv,hvt,hz,?_⟩
    have hk := lax_gate_kap F hv (theta_unitary hU) (s := s) hz
    rw [twist_apply, ← neg_eq_iff_eq_neg, ← Matrix.neg_mul, ← Matrix.mul_neg,
      ← hk, conj_cancel' (unitary_prod hv (theta_unitary hU))]

end Kpz.ThermalRegister
