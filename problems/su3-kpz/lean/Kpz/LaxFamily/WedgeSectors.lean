import Kpz.LaxFamily.SectorScale
import Kpz.LaxFamily.WedgeAux

/-!
# (R5) for exterior-power sites

lem:wedge-sector. The auxiliary spaces `Sym^s ℂ^d` are those of the permutation
chain, so the sector decomposition and the degree filtration are Part I's (`permSec`,
`permFilt`). By `pjl_offdiag` both sector chains have off-diagonal entries
`κ_X⁴ c_V/(16 W_s²) Q_jl` with the same `Q_jl`; with `κ_X = 2` in both cases,
`c_V = a(d-a)/(2d(d-1))`, `W_s = (s+a)²/4` for `∧^a ℂ^d` and `c_V = 1/(2d)`, `W_s = (s+1)²/4`
for `ℂ^d`, this gives `p_jl = c_{s,a} p^{(1)}_jl` with `c_{s,a} = κ_a ((s+1)/(s+a))⁴`. By
`pjl_row_sum` both chains have the same row sums, equal to `1` by Part I (`pkl_row`), so
`P = c_{s,a} P^{(1)} + (1 - c_{s,a})`, and `m = m^{(1)}/c_{s,a}` solves the first-step
equations, where `m^{(1)}` are Part I's hitting times (`Kpz.Rows.Finite.Chain.hitm`).

* `wedge_pjl`: `p_jl = c_{s,a} p^{(1)}_jl + δ_jl (1 - c_{s,a})`.
* `wedge_R5`: (R5) with `C_deg = d` and `C_abs = 12 d²(d+1)(d-1)² / (κ_a (2/(a+1))⁴)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Rows.Finite

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

/-- `c_{s,a} = κ_a ((s+1)/(s+a))⁴`. -/
abbrev cSA (d a s : ℕ) : ℝ := kappaA d a * (((s : ℝ) + 1) / ((s : ℝ) + a)) ^ 4

lemma cSA_pos (ha : 1 ≤ a) (had : a + 1 ≤ d) (s : ℕ) : 0 < cSA d a s := by
  have := kappaA_pos ha had
  unfold cSA; positivity

lemma cSA_ge (ha : 1 ≤ a) (had : a + 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) :
    kappaA d a * (2 / ((a : ℝ) + 1)) ^ 4 ≤ cSA d a s := by
  have hk := kappaA_pos ha had
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold cSA
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The sector chain of the wedge gate in terms of Part I's (lem:wedge-sector):
`p_jl = c_{s,a} p^{(1)}_jl + δ_jl (1 - c_{s,a})`. -/
lemma wedge_pjl (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d)
    {s : ℕ} (hs : 1 ≤ s) (j l : Fin (s + 1)) :
    LaxData.pjl ((wedgeData D hd hD a).R s 0) (Pj d s j) (Pj d s l)
      = cSA d a s * pkl d s j l + (if j = l then 1 - cSA d a s else 0) := by
  have hS' := fund_isDefiningSU hd hD
  have hN := wedge_N_pos D hd hD
  have hn : 2 ≤ n := S.two_le
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hjs : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  set Sec := permSec s hS' with hSec
  have hRw := wedge_R1 D hd hD w hV s hs
  have hRp := perm_R1 hS' s hs
  -- off-diagonal entries
  have hoff : ∀ l : Fin (s + 1), j ≠ l →
      LaxData.pjl ((wedgeData D hd hD a).R s 0) (Pj d s j) (Pj d s l) = cSA d a s * pkl d s j l := by
    intro l hjl
    have h1 := pjl_offdiag (wedgeData D hd hD a) s hRw.1 hRw.2 Sec j l hjl
    have h2 := pjl_offdiag (permData (fundSetting S.𝔤 D hd) hS') s hRp.1 hRp.2 Sec j l hjl
    have h3 : LaxData.pjl ((permData (fundSetting S.𝔤 D hd) hS').R s 0) (Sec.P j) (Sec.P l)
        = pkl d s j l := pjl_eq s hS' hjs l
    have hQ : Qsec ((wedgeData D hd hD a).aux s) (Sec.P j) (Sec.P l)
        = Qsec ((permData (fundSetting S.𝔤 D hd) hS').aux s) (Sec.P j) (Sec.P l) := rfl
    change LaxData.pjl ((wedgeData D hd hD a).R s 0) (Sec.P j) (Sec.P l) = _
    rw [h1, hQ]
    rw [h2] at h3
    rw [← h3]
    have hcw := wedge_cV D hd hD w hV ha had
    have hcp : (fundSetting S.𝔤 D hd).V.cT = 1 / (2 * d) := permData_cV hS' hN
    change (2 : ℝ) ^ 4 * S.V.cT / (16 * (((s : ℝ) + a) ^ 2 / 4) ^ 2) * _
      = cSA d a s * ((2 : ℝ) ^ 4 * (fundSetting S.𝔤 D hd).V.cT
          / (16 * (((s : ℝ) + 1) ^ 2 / 4) ^ 2) * _)
    rw [hcw, hcp]
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hsa : (s : ℝ) + a ≠ 0 := by positivity
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    unfold cSA kappaA
    field_simp
  -- row sums
  have hrow : ∑ l : Fin (s + 1), LaxData.pjl ((wedgeData D hd hD a).R s 0) (Pj d s j) (Pj d s l)
      = 1 := by
    have hUw := (Rof_unitary ((wedgeData D hd hD a).aux s) (wedgeData D hd hD a).κX
      ((wedgeData D hd hD a).c s) ((wedgeData D hd hD a).W s) 0 (by simpa using hRw.1) hRw.2).2
    have hUp := (Rof_unitary ((permData (fundSetting S.𝔤 D hd) hS').aux s)
      (permData (fundSetting S.𝔤 D hd) hS').κX ((permData (fundSetting S.𝔤 D hd) hS').c s)
      ((permData (fundSetting S.𝔤 D hd) hS').W s) 0 (by simpa using hRp.1) hRp.2).2
    have e1 := pjl_row_sum Sec ((wedgeData D hd hD a).R s 0) hUw j
    have e2 := pjl_row_sum Sec ((permData (fundSetting S.𝔤 D hd) hS').R s 0) hUp j
    change ∑ l, LaxData.pjl ((wedgeData D hd hD a).R s 0) (Sec.P j) (Sec.P l) = 1
    rw [e1, ← e2]
    have e3 : ∑ l : Fin (s + 1), LaxData.pjl ((permData (fundSetting S.𝔤 D hd) hS').R s 0)
        (Sec.P j) (Sec.P l) = ∑ l : Fin (s + 1), pkl d s j l :=
      Finset.sum_congr rfl fun l _ => pjl_eq s hS' hjs l
    refine e3.trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun l => pkl d s j l) (s + 1)]
    exact pkl_row hd hjs
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl]
    have hrowp : ∑ l : Fin (s + 1), pkl d s j l = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun l => pkl d s j l) (s + 1)]
      exact pkl_row hd hjs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow hrowp
    rw [Finset.sum_congr rfl fun l hl => hoff l (Ne.symm (Finset.ne_of_mem_erase hl)),
      ← Finset.mul_sum] at hrow
    linear_combination hrow - cSA d a s * hrowp
  · rw [if_neg hjl, add_zero]
    exact hoff l hjl

/-- **(R5) for exterior-power sites** (lem:wedge-sector), with `C_deg = d` and
`C_abs = 12 d²(d+1)(d-1)²/(κ_a (2/(a+1))⁴)` (proof of lem:wedge-sector: `C_d (a+1)⁴ (16 κ_a)^{-1}`). -/
theorem wedge_R5 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    (wedgeData D hd hD a).R5 := by
  have hS' := fund_isDefiningSU hd hD
  refine ⟨(d : ℝ), 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2)
    / (kappaA d a * (2 / ((a : ℝ) + 1)) ^ 4), fun s hs => ?_⟩
  set C := secChain (t := s) hd with hC
  have hc0 := cSA_pos ha had s
  have hw : ∀ j, 1 ≤ j → j ≤ s → 0 < wt d j := fun j hj _ => wt_pos hd hj
  have hdb : ∀ j, 1 ≤ j → j < s → wt d j * C.p j (j + 1) = wt d (j + 1) * C.p (j + 1) j :=
    fun j hj1 hjt => wt_db hd hj1 hjt
  have hdn : ∀ j, 1 ≤ j → j ≤ s → 0 < C.p j (j - 1) := by
    intro j hj1 hjt
    refine lt_of_lt_of_le ?_ (pkl_lower hd hj1 hjt)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have : (0 : ℝ) < (s : ℝ) - j + 1 := by
      have : (j : ℝ) ≤ s := by exact_mod_cast hjt
      linarith
    have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have : 0 < W0 s := by unfold W0; positivity
    positivity
  have key : ∀ j : Fin (s + 1), j ≠ 0 →
      1 + ∑ l : Fin (s + 1), LaxData.pjl ((wedgeData D hd hD a).R s 0) (Pj d s j) (Pj d s l)
        * (C.hitm (wt d) l / cSA d a s) ≤ C.hitm (wt d) j / cSA d a s := by
    intro j hj
    have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hjs : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    have h := C.hit_sol (fun _ _ h => secChain_tri hd h) (wt d) hw hdb hdn j hj1 hjs
    simp only [wedge_pjl D hd hD w hV ha had hs j]
    have hc0' : cSA d a s ≠ 0 := hc0.ne'
    generalize cSA d a s = c at hc0' ⊢
    have e : ∀ l : Fin (s + 1), (c * pkl d s j l + (if j = l then 1 - c else 0))
        * (C.hitm (wt d) l / c)
        = pkl d s j l * C.hitm (wt d) l
          + (if j = l then (1 - c) * (C.hitm (wt d) l / c) else 0) := by
      intro l
      split_ifs
      · field_simp
      · field_simp; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun l => pkl d s j l * C.hitm (wt d) l) (s + 1)]
    have h' : 1 + ∑ l ∈ range (s + 1), pkl d s j l * C.hitm (wt d) l = C.hitm (wt d) j := h
    apply le_of_eq
    rw [← add_assoc, h']
    field_simp
    ring
  refine ⟨permSec s hS', { permFilt s hS' with }, fun j => C.hitm (wt d) j / cSA d a s,
    ?_, ?_, fun j hj => key j hj, ?_⟩
  · simp [Chain.hitm]
  · intro j
    exact div_nonneg (C.hitm_nonneg (wt d) hw hdn j (Nat.lt_succ_iff.mp j.isLt)) hc0.le
  · intro j
    have hjs : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    have hk := kappaA_pos ha had
    have hL : 0 ≤ Kpz.Rows.Lsec s := by
      unfold Kpz.Rows.Lsec
      have : (0 : ℝ) ≤ Real.log (2 + s) := Real.log_nonneg (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
      positivity
    have hm : C.hitm (wt d) j ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Kpz.Rows.Lsec s :=
      (C.hitm_le (wt d) hw hdn j hjs).trans (hitm_le hd hs)
    have hK : 0 ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Kpz.Rows.Lsec s := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      positivity
    calc C.hitm (wt d) j / cSA d a s
        ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Kpz.Rows.Lsec s / cSA d a s :=
          div_le_div_of_nonneg_right hm hc0.le
      _ ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Kpz.Rows.Lsec s
            / (kappaA d a * (2 / ((a : ℝ) + 1)) ^ 4) :=
          div_le_div_of_nonneg_left hK (by positivity) (cSA_ge ha had hs)
      _ = _ := by unfold Kpz.Rows.Lsec; ring

end Kpz.LaxFamily
