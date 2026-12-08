import Kpz.Setting.Swap
import Kpz.Rows.SwapCommute

/-!
# Rows commute with the dynamics

lem:row-K, for every `s` and every real `u`, using no external theorem:

* `inner_K_Trow`: `⟨KF, T_{s,u}O⟩ = ⟨F, T_{s,u}KO⟩` for local `F`, `O` (from `Kpz.Rows.Finite`'s
  finite-volume identity `Kpz.Rows.Finite.rowK_pair`);
* `inner_K_TrowA`: the same for `T^*`;
* `Trow_U`, `TrowA_U`: `T U_t = U_t T` and `T^* U_t = U_t T^*` for every `t`.

The manuscript's intermediate statements "`T` maps `𝒜_loc` into `D(K)`" and "`T` commutes with
the spectral projections of `K`" are not stated: no closure of `K` is constructed here.
The group statement is obtained directly from the pairing identity by the double-series lemma
`AnalyticGen.intertwine`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- **lem:row-K**, pairing form: `⟨KF, TO⟩ = ⟨F, TKO⟩` for local `F`, `O`. -/
theorem inner_K_Trow (s : ℕ) (u : ℝ) {F O : Hs d} (hF : F ∈ Loc d) (hO : O ∈ Loc d) :
    ⟪(swapBond d).Kfun F, (symGate s u).Trow O⟫_ℂ = ⟪F, (symGate s u).Trow ((swapBond d).Kfun O)⟫_ℂ := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨N', hN'⟩ := hO
  set M := max N N' with hM
  have h1 : F ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset (by have := le_max_left N N'; omega)
      (by have := le_max_left N N'; push_cast; omega)) hN
  have h2 : O ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset (by have := le_max_right N N'; omega)
      (by have := le_max_right N N'; push_cast; omega)) hN'
  set b : ℤ := -(M : ℤ) - 1 with hb
  set L : ℕ := 2 * M + 1 + 2 with hL
  have hsub : Iv (-(M : ℤ)) (2 * M + 1) ⊆ Iv b L := Iv_subset (by omega) (by push_cast; omega)
  have eF : emb b L (toMat b L F) = F := emb_eq_of_mem (HL_mono hsub h1)
  have eO : emb b L (toMat b L O) = O := emb_eq_of_mem (HL_mono hsub h2)
  have cF : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm (toMat b L F) := by
    intro j hj
    refine comm_toMat h1 b j ?_
    simp only [Iv, Set.mem_setOf_eq]; rcases hj with h | h <;> (push_cast; omega)
  have cO : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm (toMat b L O) := by
    intro j hj
    refine comm_toMat h2 b j ?_
    simp only [Iv, Set.mem_setOf_eq]; rcases hj with h | h <;> (push_cast; omega)
  show ⟪(swapBond d).Kfun F, (symGate s u).Trow O⟫_ℂ = ⟪F, (symGate s u).Trow ((swapBond d).Kfun O)⟫_ℂ
  rw [(swapBond d).Kfun_eq h1 (b := b) (L := L) (by omega) (by push_cast; omega),
    (swapBond d).Kfun_eq h2 (b := b) (L := L) (by omega) (by push_cast; omega), KΛ_eq_emb,
    KΛ_eq_emb]
  conv_lhs => rw [← eO]
  conv_rhs => rw [← eF]
  rw [Kpz.Rows.Gate.inner_Trow_emb, Kpz.Rows.Gate.inner_Trow_emb, Kpz.Rows.TcU_eq_Tu, Kpz.Rows.TcU_eq_Tu]
  exact Kpz.Rows.Finite.rowK_pair s u cF cO

/-- lem:row-K for the adjoint row. -/
theorem inner_K_TrowA (s : ℕ) (u : ℝ) {F O : Hs d} (hF : F ∈ Loc d) (hO : O ∈ Loc d) :
    ⟪(swapBond d).Kfun F, (symGate s u).TrowA O⟫_ℂ = ⟪F, (symGate s u).TrowA ((swapBond d).Kfun O)⟫_ℂ := by
  rw [Kpz.Rows.Gate.inner_TrowA, Kpz.Rows.Gate.inner_TrowA, ← inner_conj_symm, ← inner_K_Trow s u hO hF, inner_conj_symm]

/-- **lem:row-K**: the rows commute with the dynamics, `T_{s,u} U_t = U_t T_{s,u}`. -/
theorem Trow_U (s : ℕ) (u : ℝ) (t : ℝ) (v : Hs d) : (symGate s u).Trow (U t v) = U t ((symGate s u).Trow v) :=
  (swapBond d).U_comm_of ((symGate s u).Trow) (fun _ _ hF hO => inner_K_Trow s u hF hO) t v

/-- lem:row-K, adjoint rows: `T^* U_t = U_t T^*`. -/
theorem TrowA_U (s : ℕ) (u : ℝ) (t : ℝ) (v : Hs d) : (symGate s u).TrowA (U t v) = U t ((symGate s u).TrowA v) :=
  (swapBond d).U_comm_of ((symGate s u).TrowA) (fun _ _ hF hO => inner_K_TrowA s u hF hO) t v

end Kpz.Rows
