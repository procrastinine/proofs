import Kpz.Setting.Charge

/-! The nearest-neighbour permutation as a conserved Hermitian bond, its dynamics
and its thermodynamic charge correlation. -/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### The swap bond -/

lemma Psw01_ne : (0 : Fin 2) ≠ 1 := by decide

lemma Psw_mul_self {L : ℕ} {i j : Fin L} (hij : i ≠ j) : Psw (d := d) i j * Psw i j = 1 :=
  swap_mul_swap (siteMU_commutes hij)

lemma Psw_unitary {L : ℕ} {i j : Fin L} (hij : i ≠ j) : (Psw (d := d) i j)ᴴ * Psw i j = 1 := by
  rw [Psw_conjTranspose hij, Psw_mul_self hij]

lemma padL_Psw01 {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) :
    padL d b L o 2 (Psw (0 : Fin 2) 1) = Psw ⟨o, by omega⟩ ⟨o + 1, by omega⟩ :=
  padL_Psw hL b 0 1 _ _ (by simp) (by simp)

lemma ne_succ_fin {L o : ℕ} (hL : o + 2 ≤ L) :
    (⟨o, by omega⟩ : Fin L) ≠ ⟨o + 1, by omega⟩ := by
  intro e; have := congrArg Fin.val e; simp at this

variable (d) in
/-- **The swap bond** `h = P_{01}`: a unitary Hermitian bond, `M = 1`. -/
def swapBond : Bond d where
  h := Psw (0 : Fin 2) 1
  herm := Psw_conjTranspose Psw01_ne
  M := 1
  one_le_M := le_rfl
  norm_mul_le := fun hL b Y => by
    rw [padL_Psw01 hL, norm_emb_mul_left b (Psw_unitary (ne_succ_fin hL)), one_mul]
  norm_mul_le' := fun hL b Y => by
    rw [padL_Psw01 hL, norm_emb_mul_right b (by
      rw [Psw_conjTranspose (ne_succ_fin hL), Psw_mul_self (ne_succ_fin hL)]), one_mul]

@[simp] lemma swapBond_M : (swapBond d).M = 1 := rfl

lemma swapBond_h : (swapBond d).h = Psw (0 : Fin 2) 1 := rfl

/-- The interval Hamiltonian of the swap bond is `H_I = Σ_{x<L-1} P_{x,x+1}` (`Kpz.Rows.Finite.HI`). -/
theorem HZ_swap (b : ℤ) (L : ℕ) : (swapBond d).HZ b L = Kpz.Rows.Finite.HI d L := by
  unfold Bond.HZ Kpz.Rows.Finite.HI
  rw [Ico_eq_image, Finset.sum_image (fun x _ y _ h => by
    apply Fin.ext; have : (x : ℤ) = y := by linarith
    exact_mod_cast this)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Bond.bondF
  have hx := x.isLt
  by_cases h : x.val + 1 < L
  · rw [dite_eq_left (by constructor <;> omega), dite_eq_left h, swapBond_h,
      padL_Psw (by omega) b 0 1 x ⟨x.val + 1, h⟩ (by simp) (by simp)]
  · rw [dite_eq_right (by omega), dite_eq_right h]

/-- The swap conserves every one-site charge: `[P_{01}, q ⊗ 1 + 1 ⊗ q] = 0`. -/
theorem swap_conserves (q : Matrix (Fin d) (Fin d) ℂ) : (swapBond d).Conserves q := by
  unfold Bond.Conserves
  rw [swapBond_h, Matrix.mul_add, Matrix.add_mul, ← loc_mul_Psw Psw01_ne q,
    ← loc'_mul_Psw Psw01_ne q, add_comm]

variable {q : Matrix (Fin d) (Fin d) ℂ}

/-- The current of the swap bond is the current `j = i(q_0 - q_1)P_{01}` of eq:current. -/
theorem jcur2_swap : (swapBond d).jcur2 q = jcur q 0 1 := by
  unfold Bond.jcur2 jcur
  rw [swapBond_h, ← loc_mul_Psw Psw01_ne q, Matrix.sub_mul]

theorem jv_swap (x : ℤ) : (swapBond d).jv q x = jv q x := by
  unfold Bond.jv Kpz.Rows.jv; rw [jcur2_swap]

theorem xv_swap : (swapBond d).xv q = xv q := by
  rw [Bond.xv_eq, jv_swap, xv_eq]

/-- `ι = ‖𝗑‖² = 2` for the permutation chain. -/
theorem iota_swap (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : (swapBond d).iota q = 2 := by
  rw [← (swapBond d).norm_xv_sq hqH hq0, xv_swap, norm_xv hqH hq0 hq,
    Real.sq_sqrt (by norm_num)]

/-! ### The objects of the permutation chain -/

/-- `K` as a linear map on `𝒜_loc`. -/
abbrev Kloc : Loc d →ₗ[ℂ] Loc d := (swapBond d).Kloc

/-- The finite-volume Liouvillian `K_Λ = E_Λ [H_Λ, E_Λ ·]`, `Λ = [b, b+L)`. -/
abbrev KΛ (b : ℤ) (L : ℕ) : Hs d →L[ℂ] Hs d := (swapBond d).KΛ b L

/-- `K_Λ` as a linear map on `𝒜_loc`. -/
abbrev KΛloc (b : ℤ) (L : ℕ) : Loc d →ₗ[ℂ] Loc d := (swapBond d).KΛloc b L

/-- The dynamics `U_t = e^{itK}` of the permutation chain on `ℋ`. -/
abbrev U (t : ℝ) : Hs d →L[ℂ] Hs d := (swapBond d).U t

/-- The finite-volume dynamics `e^{itK_Λ}`. -/
abbrev UΛ (b : ℤ) (L : ℕ) (t : ℝ) : Hs d →L[ℂ] Hs d := (swapBond d).UΛ b L t

/-- The charge correlation `c_t(x) = Re ⟨q_x, U_t q_0⟩/χ` (lem:symmetries). -/
abbrev ct (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (x : ℤ) : ℝ := (swapBond d).ct q t x

end Kpz.Setting
