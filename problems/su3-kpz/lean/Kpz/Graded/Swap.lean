import Kpz.Graded.Row
import Kpz.Setting.Shift

/-!
# Moving a block charge by the graded transposition
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Graded

variable {d L o : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd]

lemma bond_sq : (bond odd).h * (bond odd).h = 1 := by
  have h : swapM odd * swapM odd = 1 := by
    ext ⟨a, c⟩ ⟨b, e⟩
    have h1 := swapM_sum odd a c (fun y => swapM odd y (b, e))
    simp only [smul_eq_mul] at h1
    rw [Matrix.mul_apply, h1, Matrix.one_apply]
    simp only [swapM, of_apply, Prod.mk.injEq, and_comm (a := c = e),
      mul_ite, mul_zero, sg_comm odd c a, sg_sq]
  change toCfg (swapM odd) * toCfg (swapM odd) = _
  rw [← toCfg_mul, h, ← one_kronecker_one, toCfg_kron_one, loc_one]

lemma placed_unitary (hL : o + 2 ≤ L) (b : ℤ) :
    let H := padL d b L o 2 (bond odd).h
    Hᴴ = H ∧ H * Hᴴ = 1 := by
  dsimp only
  rw [← padL_conjTranspose hL, (bond odd).herm, ← padL_mul hL, bond_sq, padL_one]
  exact ⟨rfl, rfl⟩

variable {odd} {q : Matrix (Fin d) (Fin d) ℂ}

lemma bond_moves (hq : Block odd q) :
    (bond odd).h * loc (0 : Fin 2) q = loc (1 : Fin 2) q * (bond odd).h := by
  change toCfg (swapM odd) * _ = _ * toCfg (swapM odd)
  rw [← toCfg_kron_one, ← toCfg_one_kron, ← toCfg_mul, ← toCfg_mul]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  have h1 := swapM_sum odd a c (fun y => (q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) y (b, e))
  have h2 := swapM_sum' odd b e (fun y => ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ q) (a, c) y)
  simp only [smul_eq_mul] at h1 h2
  rw [Matrix.mul_apply, Matrix.mul_apply, h1, sum_congr rfl fun y _ => mul_comm _ _, h2]
  simp only [kronecker_apply, Matrix.one_apply]
  by_cases h : a = e
  · subst e; rw [ite_eq_left rfl, mul_one, one_mul, sg_comm odd a c,
      mul_comm (sg odd c a), mul_comm (sg odd b a), sg_block hq]
  · simp [h]

lemma placed_moves (hq : Block odd q) (hL : o + 2 ≤ L) (b : ℤ) :
    let H := padL d b L o 2 (bond odd).h
    H * loc ⟨o, by omega⟩ q * H = loc ⟨o+1, hL⟩ q := by
  have he : (bond odd).h * loc (0 : Fin 2) q * (bond odd).h = loc (1 : Fin 2) q := by
    rw [bond_moves hq, mul_assoc, bond_sq, mul_one]
  have e := congrArg (padL d b L o 2) he
  rw [padL_mul hL, padL_mul hL, padL_loc hL b 0 ⟨o, by omega⟩ (by simp),
    padL_loc hL b 1 ⟨o+1,hL⟩ (by simp)] at e
  exact e

lemma placed_current (hq : Block odd q) (hL : o + 2 ≤ L) (b : ℤ) :
    let H := padL d b L o 2 (bond odd).h
    let Y := loc (⟨o, by omega⟩ : Fin L) q
    padL d b L o 2 ((bond odd).jcur2 q) = Complex.I • (Y * H - H * Y) := by
  have e : (bond odd).jcur2 q = Complex.I •
      (loc (0 : Fin 2) q * (bond odd).h - (bond odd).h * loc 0 q) := by
    have hc := bond_conserves hq
    unfold Bond.Conserves at hc
    rw [mul_add, add_mul] at hc
    rw [Bond.jcur2, sub_eq_sub_iff_add_eq_add.mpr (by
      simpa only [add_comm] using hc)]
  rw [e, map_smul, map_sub, padL_mul hL, padL_mul hL, padL_loc hL b 0 ⟨o, by omega⟩ (by simp)]

end Kpz.Graded
