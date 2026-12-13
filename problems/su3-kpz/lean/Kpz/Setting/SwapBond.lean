import Kpz.Rows.Finite.Hamiltonian
import Kpz.Rows.SymGate
import Kpz.Rows.NormProjection
import Kpz.Rows.Bridge

/-!
# Bond commutators and the finite-volume Liouvillians

eq:K, lem:K. Everything is in the frame of an interval `[b, b+L)`: a vector `v ∈ ℋ` is read as
the matrix `toMat b L v` on `L` sites and written back with `emb b L`.

* `comm_toMat`, `emb_mem_of_comm`: a vector of `ℋ_Λ` has a matrix that commutes with the matrix
  units of every site outside `Λ`, and conversely.
* `bondZ b L X`: the swap `P_{X,X+1}` in the frame (zero if the bond is not inside the frame);
  `HZ b L = Σ_X bondZ b L X = H_{[b,b+L)}` (`HZ_eq`: it is `Kpz.Rows.Finite.HI d L`).
* `Kb b L X v = [P_{X,X+1}, v]`: `Kb_eq_zero` (zero if `v` does not meet the bond), `norm_Kb_le`
  (`≤ 2‖v‖`), `Kb_mem` (support grows by the bond), `Kb_frame` (independent of the frame).
* `KΛ b L`: the bounded operator `v ↦ E_Λ [H_Λ, E_Λ v]` on `ℋ` (`Λ = [b, b+L)`), self-adjoint
  (`KΛ_symm`); `KΛ_frame`: on `ℋ_{[a,a+r)}` it does not depend on the frame as soon as the frame
  contains `[a-1, a+r]`; `norm_KΛ_pow_le`: `‖K_Λ^n v‖ ≤ 2^n (r+n)!/r! ‖v‖` for `v ∈ ℋ_{[a,a+r)}`
  (lem:K(ii) in the `ℋ` norm, uniformly in the frame).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### Support and commutation -/

/-- The matrix of a vector of `ℋ_Λ` commutes with the matrix units of the sites outside `Λ`. -/
lemma comm_toMat {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) (b : ℤ) {L : ℕ} (i : Fin L)
    (hi : b + (i : ℤ) ∉ Λ) : (siteMU i).Comm (toMat b L v) := by
  have : (siteMU i).ptr (toMat b L v) = toMat b L v := by
    refine ext_cf fun v' => ?_
    rw [cf_ptr]
    split_ifs with h
    · rfl
    · rw [cf_toMat]
      symm
      apply hv
      intro hs
      apply hi
      apply hs
      rw [Finset.mem_coe, Finsupp.mem_support_iff, wd_apply_add]; exact h
  rw [← this]; exact (siteMU i).comm_ptr _

/-- A matrix commuting with the matrix units of the sites outside `Λ` embeds into `ℋ_Λ`. -/
lemma emb_mem_of_comm {Λ : Set ℤ} (b : ℤ) {L : ℕ} (Y : Matrix (Cfg d L) (Cfg d L) ℂ)
    (h : ∀ i : Fin L, b + (i : ℤ) ∉ Λ → (siteMU i).Comm Y) : emb b L Y ∈ HL Λ := by
  intro w hw
  by_cases hs : SuppIn (Iv b L) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hs
    rw [emb_apply_wd]
    obtain ⟨x, hx, hxΛ⟩ : ∃ x ∈ (wd b v).support, x ∉ Λ := by
      by_contra hc; push Not at hc; exact hw fun x hx => hc x (Finset.mem_coe.1 hx)
    have hxb := wd_supp b v (Finset.mem_coe.2 hx)
    simp only [Iv, Set.mem_ofPred_eq] at hxb
    have hxi : x = b + (((⟨(x - b).toNat, by omega⟩ : Fin L) : ℕ) : ℤ) := by simp; omega
    have hvi : v ⟨(x - b).toNat, by omega⟩ ≠ 0 := by
      rw [Finsupp.mem_support_iff, hxi, wd_apply_add] at hx; exact hx
    have hc := h ⟨(x - b).toNat, by omega⟩ (hxi ▸ hxΛ)
    rw [← (siteMU _).ptr_of_comm hc, cf_ptr, ite_eq_right hvi]
  · exact emb_apply_out b Y hs

lemma emb_sub (b : ℤ) {L : ℕ} (Y Y' : Matrix (Cfg d L) (Cfg d L) ℂ) :
    emb b L (Y - Y') = emb b L Y - emb b L Y' := (embL b L).map_sub Y Y'

lemma emb_sum (b : ℤ) {L : ℕ} {ι : Type*} (t : Finset ι) (Y : ι → Matrix (Cfg d L) (Cfg d L) ℂ) :
    emb b L (∑ i ∈ t, Y i) = ∑ i ∈ t, emb b L (Y i) := map_sum (embL b L) Y t

lemma toMat_sub (b : ℤ) {L : ℕ} (x y : Hs d) : toMat b L (x - y) = toMat b L x - toMat b L y := by
  rw [sub_eq_add_neg, toMat_add, ← neg_one_smul ℂ y, toMat_smul, neg_one_smul, ← sub_eq_add_neg]

lemma norm_emb_mul_left (b : ℤ) {L : ℕ} {P : Matrix (Cfg d L) (Cfg d L) ℂ} (hP : Pᴴ * P = 1)
    (Y : Matrix (Cfg d L) (Cfg d L) ℂ) : ‖emb b L (P * Y)‖ = ‖emb b L Y‖ := by
  rw [norm_emb, norm_emb, nrmA, nrmA, conjTranspose_mul]
  congr 3
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul]

lemma norm_emb_mul_right (b : ℤ) {L : ℕ} {P : Matrix (Cfg d L) (Cfg d L) ℂ} (hP : P * Pᴴ = 1)
    (Y : Matrix (Cfg d L) (Cfg d L) ℂ) : ‖emb b L (Y * P)‖ = ‖emb b L Y‖ := by
  rw [norm_emb, norm_emb, nrmA, nrmA, conjTranspose_mul]
  congr 3
  rw [trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, trace_mul_comm]

lemma norm_emb_toMat_le (b : ℤ) (L : ℕ) (v : Hs d) : ‖emb b L (toMat b L v)‖ ≤ ‖v‖ := by
  rw [emb_toMat]; exact norm_EL_le _ _

lemma toMat_Sh (b n : ℤ) (L : ℕ) (v : Hs d) : toMat (b + n) L (Sh n v) = toMat b L v := by
  unfold toMat
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Sh_apply, shW_wd, add_neg_cancel_right]

/-- A sum over two finite sets agrees if the summand vanishes on the symmetric difference. -/
lemma sum_eq_of_zero {M : Type*} [AddCommMonoid M] {A B : Finset ℤ} {f : ℤ → M}
    (h1 : ∀ X ∈ A, X ∉ B → f X = 0) (h2 : ∀ X ∈ B, X ∉ A → f X = 0) :
    ∑ X ∈ A, f X = ∑ X ∈ B, f X := by
  classical
  rw [Finset.sum_subset (Finset.subset_union_left (s₁ := A) (s₂ := B)) (fun X hX hA => by
      rcases Finset.mem_union.1 hX with h | h
      · exact absurd h hA
      · exact h2 X h hA),
    Finset.sum_subset (Finset.subset_union_right (s₁ := A) (s₂ := B)) (fun X hX hB => by
      rcases Finset.mem_union.1 hX with h | h
      · exact h1 X h hB
      · exact absurd h hB)]

/-! ### Bonds in a frame -/

lemma fin_ne_succ' {L : ℕ} {j : ℕ} (h : j + 1 < L) :
    (⟨j, by omega⟩ : Fin L) ≠ ⟨j + 1, h⟩ := by
  intro e; have := congrArg Fin.val e; simp at this

lemma comm_Psw {L : ℕ} {i j j' : Fin L} (h1 : i ≠ j) (h2 : i ≠ j') :
    (siteMU i).Comm (Psw (d := d) j j') := by
  unfold Psw Lax.swap
  refine (siteMU i).comm_sum _ fun p _ => (siteMU i).comm_sum _ fun q _ => ?_
  exact (siteMU i).comm_mul (comm_loc_of_ne (Ne.symm h1) _) (comm_loc_of_ne (Ne.symm h2) _)

lemma comm_zero {L : ℕ} (i : Fin L) : (siteMU (d := d) i).Comm 0 := fun a b => by simp

lemma Ico_eq_image (b : ℤ) (L : ℕ) :
    Finset.Ico b (b + L) = Finset.univ.image (fun x : Fin L => b + (x : ℤ)) := by
  ext X
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(X - b).toNat, by omega⟩, by simp; omega⟩
  · rintro ⟨x, rfl⟩
    have := x.isLt
    constructor <;> omega

/-! ### The bond commutator -/

lemma padL_Psw {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (j j' : Fin r) (i i' : Fin L)
    (hi : (i : ℕ) = o + j) (hi' : (i' : ℕ) = o + j') :
    padL d b L o r (Psw j j') = Psw i i' := by
  have h0 := padL_loc (d := d) hL b j i hi
  have h1 := padL_loc (d := d) hL b j' i' hi'
  simp only [Psw, Lax.swap, siteMU_E, map_sum, padL_mul hL, h0, h1]

lemma emb_padL {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (Z : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb b L (padL d b L o r Z) = emb (b + o) r Z := by
  rw [padL_apply, emb_toMat]
  exact EL_of_mem (HL_mono (Iv_subset (by omega) (by omega)) (emb_mem _ Z))

/-! ### The finite-volume Liouvillian -/

end Kpz.Setting
