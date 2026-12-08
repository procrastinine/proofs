import Kpz.Rows.SwapCharge

/-!
# The column reduction of lem:column in `ℋ`

The two `ℋ`-level facts in the first paragraph of the proof of lem:column:

* `inner_column_vanish`: if every word of `O` contains the site `0` (e.g. `O ∈ 𝒦`, whose
  words have rightmost point `0`, sec:fibers), then `⟨O, T_{s,u}^n 𝖲^m 𝗑⟩ = 0` for `m ≤ -2`,
  because `T^n 𝖲^m 𝗑 ∈ ℋ_{(-∞,m+1]}` (lem:row-basic (iii)).
* `inner_column_local`: if `O` is supported in `[-R₀+1, 0]`, `R₀ ≥ 2`, and `m ≥ -1`, then with
  `I_m = [-R₀+1, m+1]`, `⟨O, T^n 𝖲^m 𝗑⟩ = ⟨O, 𝒯_{I_m}^n 𝖲^m 𝗑⟩` is the finite-volume pairing
  `d^{-|I_m|} Tr(O^* 𝒯_{I_m}^n (𝖲^m 𝗑))` (lem:row-basic (iv) and lem:row-powers).

Here `m ≥ -1` is written `m = k - 1` with `k : ℕ`, so `|I_m| = R₀ + k`.  The same statements
hold for any vector `x ∈ ℋ_{[m, m+1]}` in place of `𝖲^m 𝗑` (`inner_pow_vanish`,
`inner_pow_local`, for the row of any gate).  The rest of lem:column (the Fourier series and the colligation argument)
is in `Kpz.CurrentBound` (`Kpz/CurrentBound/ColumnCore.lean`, `Kpz/CurrentBound/Colligation.lean`).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.CurrentBound

open Kpz.Rows Kpz.Setting

variable {d s : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- If every word of `O` contains the site `c+1`, then `O ⊥ ℋ_{(-∞,c]}`. -/
lemma inner_eq_zero_of_anchor {O v : Hs d} {c : ℤ}
    (hO : ∀ w, (O : Word d → ℂ) w ≠ 0 → c + 1 ∈ w.support) (hv : v ∈ HL (Set.Iic c)) :
    ⟪O, v⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases h : (O : Word d → ℂ) w = 0
  · left; exact h
  · right
    refine hv w fun hw => ?_
    have := hw (Finset.mem_coe.2 (hO w h))
    simp only [Set.mem_Iic] at this; omega

lemma inner_EL_of_mem {Λ : Set ℤ} {O : Hs d} (hO : O ∈ HL Λ) (v : Hs d) :
    ⟪O, EL Λ v⟫_ℂ = ⟪O, v⟫_ℂ := by
  have h0 : ⟪O, v - EL Λ v⟫_ℂ = 0 := by
    refine inner_eq_zero_of _ _ fun w => ?_
    classical
    by_cases hw : SuppIn Λ w
    · right; rw [lp.coeFn_sub, Pi.sub_apply, EL, cproj_apply_pos _ hw, sub_self]
    · left; exact hO w hw
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

/-- `⟨O, T^n x⟩ = 0` for the row `T` of any gate, `x ∈ ℋ_{[m, m+1]}`, `m ≤ -2`, when every word
of `O` contains `0`. -/
theorem inner_pow_vanish (G : Gate α d) {O : Hs d}
    (hO : ∀ w, (O : Word d → ℂ) w ≠ 0 → (0 : ℤ) ∈ w.support)
    {m : ℤ} (hm : m ≤ -2) {x : Hs d} (hx : x ∈ HL (Iv m 2)) (n : ℕ) :
    ⟪O, (G.Trow ^ n) x⟫_ℂ = 0 := by
  refine inner_eq_zero_of_anchor (c := -1) (fun w hw => by simpa using hO w hw) ?_
  refine G.Trow_pow_mem_Iic (HL_mono (fun y hy => ?_) hx) n
  simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hy ⊢; push_cast at hy; omega

/-- lem:column, the terms `m ≤ -2`: `⟨O, T_{s,u}^n 𝖲^m 𝗑⟩ = 0`. -/
theorem inner_column_vanish (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) {O : Hs d}
    (hO : ∀ w, (O : Word d → ℂ) w ≠ 0 → (0 : ℤ) ∈ w.support) {m : ℤ} (hm : m ≤ -2) (n : ℕ) :
    ⟪O, ((symGate s u).Trow ^ n) (Sh m (xv q))⟫_ℂ = 0 := by
  refine inner_pow_vanish (symGate s u) hO hm ?_ n
  unfold xv; rw [Sh_emb, zero_add]; exact emb_mem m _

/-- `⟨O, T^n x⟩` (the row `T` of any gate) is the finite-volume pairing on `I = [-R₀+1, k]` when
`O` is supported in `[-R₀+1, 0]` and `x ∈ ℋ_{[k-1, k]}`. -/
theorem inner_pow_local (G : Gate α d) {R₀ k : ℕ} (hR : 2 ≤ R₀) {O x : Hs d}
    (hO : O ∈ HL (Iv (-(R₀ : ℤ) + 1) R₀)) (hx : x ∈ HL (Iv ((k : ℤ) - 1) 2)) (n : ℕ) :
    ⟪O, (G.Trow ^ n) x⟫_ℂ
      = ((d : ℂ) ^ (R₀ + k))⁻¹ * trace ((toMat (-(R₀ : ℤ) + 1) (R₀ + k) O)ᴴ
          * (G.TcU)^[n] (toMat (-(R₀ : ℤ) + 1) (R₀ + k) x)) := by
  have hOI : O ∈ HL (Iv (-(R₀ : ℤ) + 1) (R₀ + k)) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) hO
  have hxI : x ∈ HL (Iv (-(R₀ : ℤ) + 1) (R₀ + k)) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) hx
  conv_lhs => rw [← emb_eq_of_mem hOI, ← emb_eq_of_mem hxI]
  exact G.inner_Trow_pow_emb _ _ _ n

/-- lem:column, the terms `m ≥ -1` (`m = k - 1`): with `I_m = [-R₀+1, m+1]`,
`⟨O, T_{s,u}^n 𝖲^m 𝗑⟩ = ⟨O, 𝒯_{I_m}^n 𝖲^m 𝗑⟩` (finite-volume pairing). -/
theorem inner_column_local (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) {R₀ k : ℕ} (hR : 2 ≤ R₀)
    {O : Hs d} (hO : O ∈ HL (Iv (-(R₀ : ℤ) + 1) R₀)) (n : ℕ) :
    ⟪O, ((symGate s u).Trow ^ n) (Sh ((k : ℤ) - 1) (xv q))⟫_ℂ
      = ((d : ℂ) ^ (R₀ + k))⁻¹ * trace ((toMat (-(R₀ : ℤ) + 1) (R₀ + k) O)ᴴ
          * ((symGate s u).TcU)^[n] (toMat (-(R₀ : ℤ) + 1) (R₀ + k) (Sh ((k : ℤ) - 1) (xv q)))) := by
  refine inner_pow_local (symGate s u) hR hO ?_ n
  unfold xv; rw [Sh_emb, zero_add]; exact emb_mem _ _

end Kpz.CurrentBound
