import Kpz.ThermalRegister.LaxBuffer
import Kpz.LaxFamily.WedgeSectors

/-!
# Casimir ratios for symmetric powers of the defining representation

The only edges of left multiplication by a generator change the
sector index by at most one. Along that line the signed weights
are consecutive values of a rising factorial divided by d!.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


open Kpz.Rows.Finite Kpz.Inputs

def signedRatio (d j : ℕ) :=
  (-1 : ℝ)^j * ∏ k ∈ range d, ((j:ℝ)+k) / (1+k)

theorem signedRatio_step (d j : ℕ) :
    signedRatio d (j+1) * j = -signedRatio d j * ((j:ℝ)+d) := by
  have he := (prod_range_succ' (fun k : ℕ => (j:ℝ)+k) d).symm.trans
    (prod_range_succ (fun k : ℕ => (j:ℝ)+k) d)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc,
    add_right_comm (j:ℝ) _ 1] at he
  rw [signedRatio, signedRatio, pow_succ, Nat.cast_add, Nat.cast_one,
    prod_div_distrib, prod_div_distrib]
  linear_combination -(-1 : ℝ)^j / (∏ k ∈ range d, (1+(k:ℝ))) * he

theorem signedRatio_edge (d j : ℕ) :
    signedRatio d (j+1) * ((d:ℝ) + cjR d j - cjR d (j+1)) =
    signedRatio d j * ((d:ℝ) + cjR d (j+1) - cjR d j) := by
  simp only [cjR, Nat.cast_add, Nat.cast_one]
  linear_combination -2 * signedRatio_step d j

theorem signedRatio_bounds {s j : ℕ} (d : ℕ) (hj : 1 ≤ j) (hs : j ≤ s) :
    1 ≤ |signedRatio d j| ∧ |signedRatio d j| ≤ ((s:ℝ)+1)^d := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hs' : (j:ℝ) ≤ s := by exact_mod_cast hs
  have hp (k : ℕ) : 1 ≤ ((j:ℝ)+k) / (1+k) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have hu (k : ℕ) : ((j:ℝ)+k) / (1+k) ≤ (s:ℝ)+1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [signedRatio, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (prod_nonneg fun k _ => (zero_le_one.trans (hp k)))]
  refine ⟨Finset.one_le_prod₀ (fun i _ => hp i), ?_⟩
  exact (prod_le_prod₀ (fun k _ => zero_le_one.trans (hp k)) (fun k _ => hu k)).trans_eq
    (by rw [prod_const, card_range])

variable {s : ℕ}

theorem symmetric_far (hS : IsDefiningSU S) (i j : Fin (s+1)) (hij : i.val+1 < j.val) :
    ∀ b X, Pj d s j ((symAux S hS s).T b * Pj d s i X) = 0 := by
  intro b X
  have h : Pj d s i X ∈ Dm s i.val := by
    intro k hk
    rw [Pj_Pj S.two_le, ite_eq_right (by omega)]
  exact (mem_Dm s).mp ((permFilt s hS).mulL i b _ h) j hij

theorem symmetric_eigen (hS : IsDefiningSU S) (i : Fin (s+1)) (X : EA d s) :
    (symAux S hS s).cas (Pj d s i X) = (cjR d i:ℂ) • Pj d s i X := by
  have hd : 1 ≤ d := le_trans (by decide) S.two_le
  rw [cas_symAux, ← cj_eq hd]
  exact mem_Hs.mp (Pj_mem S.two_le _ _)

theorem symmetric_injective (hd : 1 ≤ d) (s : ℕ) :
    Function.Injective (fun j : Fin (s+1) => cjR d j) := by
  intro i j hij
  apply Fin.ext
  by_contra h
  exact cj_ne hd h (by rw [cj_eq hd, cj_eq hd, show cjR d i = cjR d j from hij])

/-- This criterion depends on the auxiliary representation. The
physical representation may be different from the defining one. -/
theorem symmetric_criterion {n : ℕ} {T : Setting N n} (D : Rep T.𝔤 (Fin d))
    (hd : 2 ≤ d) (hD : IsDefiningRep D) (s : ℕ) :
    RatioCriterion (S := T)
      (symAux (fundSetting T.𝔤 D hd) (fund_isDefiningSU hd hD) s) (((s:ℝ)+1)^d) := by
  have hS := fund_isDefiningSU hd hD
  have hc : T.𝔤.Cadj = d := hS.Cadj T.N_pos
  let P := permSec s hS
  refine ⟨P, ⟨fun i => cjR d i, fun i => signedRatio d i,
    fun i X => symmetric_eigen hS i X, ?_⟩, symmetric_injective (by omega) s, ?_⟩
  · intro i j
    rw [hc]
    by_cases hi : i.val + 1 < j.val
    · exact Or.inr (Or.inl (symmetric_far hS i j hi))
    by_cases hj : j.val + 1 < i.val
    · exact Or.inr (Or.inr (symmetric_far hS j i hj))
    left
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · rw [show j.val = i.val+1 by omega]
      exact signedRatio_edge _ _
    · rw [hij]
    · rw [show i.val = j.val+1 by omega]
      exact (signedRatio_edge _ _).symm
  · intro i hi
    have hi₀ : i.val ≠ 0 := fun h => hi (Fin.ext h)
    exact signedRatio_bounds d (Nat.pos_of_ne_zero hi₀)
      (Nat.lt_succ_iff.mp (show i.val < s+1 from i.isLt))

end Kpz.ThermalRegister
