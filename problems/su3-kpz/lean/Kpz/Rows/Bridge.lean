import Kpz.CurrentBound.Column

/-!
# Padding and the bridge to the column coefficients

The `ℋ`-side form of the column coefficients of lem:column in exactly the
finite-volume shape used by `Kpz.Rows.Finite`:

* `inner_column_colCoef` (`m ≥ 0`): for `O` supported in `[-R, 0]` (`R = R₀ - 1`),
  `⟨O, T_s^n 𝖲^m 𝗑⟩ = d^{-(R+1+(m+1))} Tr((padR (m+1) O)^* 𝒯^n(xcur q (R+m) (R+m+1)))`,
  with `𝒯 = Tc univ` (`Kpz.Lax`'s zero-rapidity channel) on `I_m = [-R, m+1]`, whose Lean sites
  `0, …, R` carry `O` and whose Lean sites `R+m, R+m+1` are the bond `(m, m+1)`;
* `inner_column_colCoefM1` (`m = -1`): the same on `[-R, 1]` with `padR 1` and the bond at Lean
  sites `R-1, R`.

`padR k M` is `M` on the first sites tensored with `1` on the last `k` sites, written entrywise.
The two inputs are
* `toMat_emb_tpv`: on a larger interval, `toMat` of an embedded product operator
  `⊗_j g_j` is the same product padded with identities (`padF`); hence the padding map
  `padL` is multiplicative (`padL_mul`) and sends `loc j A` to `loc (o+j) A` (`padL_loc`);
* `toMat_Sh_xv`: `toMat(𝖲^m 𝗑)` on `I_m` is `Kpz.Lax`'s `xcur q` at the bond.

`EL_Trow_pow` and `inner_Trow_pow_emb` (`Kpz/Rows/Row.lean`, on `Gate`) are the general `ℋ`-side bridge
`⟨O, T^n x⟩ = d^{-|I|} Tr(O^* 𝒯_I^n x)`; this file specializes them to the column coefficients.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### Coefficients of product operators -/

/-- The one-site Weyl coefficient `d^{-1} Tr(f_a^* A)`. -/
def cL (a : Lt d) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d : ℂ)⁻¹ * trace ((fL a)ᴴ * A)

lemma cf_tpv {r : ℕ} (v : Fin r → Lt d) (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    cf v (tpv gs) = ∏ j, cL (v j) (gs j) := by
  unfold cf cL Fv
  rw [tpv_conjTranspose, tpv_mul, trace_tpv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

lemma cL_one (a : Lt d) : cL a 1 = if a = 0 then 1 else 0 := by
  unfold cL
  rw [Matrix.mul_one, trace_conjTranspose]
  split_ifs with h
  · subst h
    rw [fL_zero, trace_one, Fintype.card_fin, Complex.star_def, Complex.conj_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d))]
  · rw [trace_fL_of_ne h, star_zero, mul_zero]

/-! ### Padding -/

/-- Pad one-site operators on `Fin r` into `Fin L` at offset `o`, with `1` elsewhere. -/
def padF {r : ℕ} (L o : ℕ) (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) (j : Fin L) :
    Matrix (Fin d) (Fin d) ℂ :=
  if h : o ≤ (j : ℕ) ∧ (j : ℕ) < o + r then gs ⟨(j : ℕ) - o, by omega⟩ else 1

/-- On `[b, b+L-1] ⊇ [b+o, b+o+r-1]`, `toMat` of an embedded product operator is the padded
product. -/
theorem toMat_emb_tpv {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ)
    (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    toMat b L (emb (b + o) r (tpv gs)) = tpv (padF L o gs) := by
  refine ext_cf fun v => ?_
  rw [cf_toMat, cf_tpv]
  by_cases hs : SuppIn (Iv (b + o) r) (wd b v)
  · rw [emb_apply_of _ hs, cf_tpv]
    have hout : ∀ j : Fin L, ¬ (o ≤ (j : ℕ) ∧ (j : ℕ) < o + r) → v j = 0 := by
      intro j hj
      by_contra hv
      have hmem : b + (j : ℤ) ∈ (wd b v).support := by
        rw [Finsupp.mem_support_iff, wd_apply_add]; exact hv
      have := hs (Finset.mem_coe.2 hmem)
      simp only [Iv, Set.mem_setOf_eq] at this
      omega
    have hinj : ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ i' ∈ (Finset.univ : Finset (Fin r)),
        (⟨o + i, by omega⟩ : Fin L) = ⟨o + i', by omega⟩ → i = i' := fun i _ i' _ h => by
      have := congrArg Fin.val h; simp only at this; exact Fin.ext (by omega)
    have hsub := Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset (Fin r)).image
      fun i : Fin r => (⟨o + i, by omega⟩ : Fin L))) (f := fun j => cL (v j) (padF L o gs j))
      (fun j _ hj => by
        have hj' : ¬ (o ≤ (j : ℕ) ∧ (j : ℕ) < o + r) := by
          rintro ⟨h1, h2⟩
          exact hj (Finset.mem_image.2 ⟨⟨j - o, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
        rw [hout j hj', padF, dif_neg hj', cL_one, if_pos rfl])
    rw [← hsub, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hw : rst (b + o) r (wd b v) i = v ⟨o + i, by omega⟩ := by
      unfold rst
      rw [show b + (o : ℤ) + (i : ℤ) = b + (((⟨o + i, by omega⟩ : Fin L) : ℕ) : ℤ) by
        simp only; push_cast; ring, wd_apply_add]
    rw [hw, padF, dif_pos (by simp)]
    congr 2; ext; simp
  · rw [emb_apply_out _ _ hs]
    obtain ⟨x, hx, hxI⟩ : ∃ x ∈ (wd b v).support, x ∉ Iv (b + o) r := by
      by_contra hc; push_neg at hc; exact hs fun x hx => hc x (Finset.mem_coe.1 hx)
    have hxb := wd_supp b v (Finset.mem_coe.2 hx)
    simp only [Iv, Set.mem_setOf_eq] at hxb hxI
    have hxj : x = b + (((⟨(x - b).toNat, by omega⟩ : Fin L) : ℕ) : ℤ) := by simp; omega
    have hvj : v ⟨(x - b).toNat, by omega⟩ ≠ 0 := by
      rw [Finsupp.mem_support_iff, hxj, wd_apply_add] at hx; exact hx
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨(x - b).toNat, by omega⟩) ?_
    have hj' : ¬ (o ≤ (x - b).toNat ∧ (x - b).toNat < o + r) := by omega
    rw [padF, dif_neg hj', cL_one, if_neg hvj]

variable (d) in
/-- The padding map `M ↦ toMat_{[b, b+L-1]}(emb_{[b+o, b+o+r-1]} M)` (`M ⊗ 1` in place). -/
def padL (b : ℤ) (L o r : ℕ) : Matrix (Cfg d r) (Cfg d r) ℂ →ₗ[ℂ] Matrix (Cfg d L) (Cfg d L) ℂ where
  toFun M := toMat b L (emb (b + o) r M)
  map_add' M N := by rw [emb_add, toMat_add]
  map_smul' c M := by rw [emb_smul, toMat_smul]; rfl

lemma padL_apply (b : ℤ) (L o r : ℕ) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padL d b L o r M = toMat b L (emb (b + o) r M) := rfl

lemma padF_mul {r L o : ℕ} (gs hs : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    padF L o (fun j => gs j * hs j) = fun j => padF L o gs j * padF L o hs j := by
  funext j; unfold padF; split_ifs <;> simp

lemma padL_Fv_mul {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (v w : Fin r → Lt d) :
    padL d b L o r (Fv v * Fv w) = padL d b L o r (Fv v) * padL d b L o r (Fv w) := by
  simp only [padL_apply, Fv]
  rw [tpv_mul, toMat_emb_tpv hL, toMat_emb_tpv hL, toMat_emb_tpv hL, padF_mul, tpv_mul]

/-- Padding is multiplicative. -/
theorem padL_mul {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (M N : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padL d b L o r (M * N) = padL d b L o r M * padL d b L o r N := by
  have h1 : ∀ (M : Matrix (Cfg d r) (Cfg d r) ℂ) (w : Fin r → Lt d),
      padL d b L o r (M * Fv w) = padL d b L o r M * padL d b L o r (Fv w) := by
    intro M w
    conv_lhs => rw [← complete M]
    conv_rhs => rw [← complete M]
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, padL_Fv_mul hL]
  conv_lhs => rw [← complete N]
  conv_rhs => rw [← complete N]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h1]

/-- Padding sends `loc j A` to `loc (o + j) A`. -/
theorem padL_loc {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (j : Fin r) (j' : Fin L)
    (hj : (j' : ℕ) = o + j) (A : Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o r (loc j A) = loc j' A := by
  rw [padL_apply, ← tpv_update_one, toMat_emb_tpv hL, ← tpv_update_one]
  refine congrArg tpv (funext fun i => ?_)
  unfold padF
  by_cases hw : o ≤ (i : ℕ) ∧ (i : ℕ) < o + r
  · rw [dif_pos hw]
    by_cases hi : i = j'
    · subst hi
      rw [Function.update_self, show (⟨(i : ℕ) - o, by omega⟩ : Fin r) = j from Fin.ext (by
        simp; omega), Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne]
      intro h; apply hi; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
  · rw [dif_neg hw, Function.update_of_ne]
    rintro rfl; omega

lemma padL_xcur {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (q : Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o 2 (xcur q (0 : Fin 2) 1) = xcur q ⟨o, by omega⟩ ⟨o + 1, by omega⟩ := by
  have h0 := padL_loc (d := d) hL b (0 : Fin 2) ⟨o, by omega⟩ (by simp)
  have h1 := padL_loc (d := d) hL b (1 : Fin 2) ⟨o + 1, by omega⟩ (by simp)
  simp only [xcur, jcur, Psw, Lax.swap, siteMU_E, map_smul, padL_mul hL, map_sub, map_sum, h0, h1]

/-- `toMat(𝖲^m 𝗑)` on `I = [b, b+L-1]` is the bond current `xcur q` at the Lean sites `o, o+1`,
where `m = b + o`. -/
theorem toMat_Sh_xv {L o : ℕ} (hL : o + 2 ≤ L) (b m : ℤ) (hm : m = b + o)
    (q : Matrix (Fin d) (Fin d) ℂ) :
    toMat b L (Sh m (xv q)) = xcur q ⟨o, by omega⟩ ⟨o + 1, by omega⟩ := by
  subst hm
  unfold xv
  rw [Sh_emb, zero_add, ← padL_apply, padL_xcur hL]

/-! ### `padR` and the column coefficients -/

/-- `padR k M = M ⊗ 1`: `M` on the first `n` sites, the identity on the last `k`. -/
def padR {n : ℕ} (k : ℕ) (M : Matrix (Cfg d n) (Cfg d n) ℂ) : Matrix (Cfg d (n + k)) (Cfg d (n + k)) ℂ :=
  fun X Y => M (fun j => X (Fin.castAdd k j)) (fun j => Y (Fin.castAdd k j))
    * ∏ j : Fin k, (1 : Matrix (Fin d) (Fin d) ℂ) (X (Fin.natAdd n j)) (Y (Fin.natAdd n j))

lemma padR_tpv {n : ℕ} (k : ℕ) (gs : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    padR k (tpv gs) = tpv (padF (n + k) 0 gs) := by
  ext X Y
  simp only [padR, tpv]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [padF, dif_pos (by simp)]
    congr 3
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [padF, dif_neg (by simp)]

lemma padR_add {n : ℕ} (k : ℕ) (M N : Matrix (Cfg d n) (Cfg d n) ℂ) :
    padR k (M + N) = padR k M + padR k N := by
  ext X Y; simp only [padR, Matrix.add_apply, add_mul]

lemma padR_smul {n : ℕ} (k : ℕ) (c : ℂ) (M : Matrix (Cfg d n) (Cfg d n) ℂ) :
    padR k (c • M) = c • padR k M := by
  ext X Y; simp only [padR, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma padR_sum {n : ℕ} (k : ℕ) {ι : Type*} (t : Finset ι) (f : ι → Matrix (Cfg d n) (Cfg d n) ℂ) :
    padR k (∑ i ∈ t, f i) = ∑ i ∈ t, padR k (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext X Y; simp [padR]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, padR_add, ih]

/-- On `[a, a+n+k-1]`, a vector supported in `[a, a+n-1]` is `padR k` of its matrix. -/
theorem toMat_eq_padR {n : ℕ} (k : ℕ) {a : ℤ} {O : Hs d} (hO : O ∈ HL (Iv a n)) :
    toMat a (n + k) O = padR k (toMat a n O) := by
  have e := padL_apply (d := d) a (n + k) 0 n (toMat a n O)
  simp only [Nat.cast_zero, add_zero] at e
  conv_lhs => rw [← emb_eq_of_mem hO]
  rw [← e]
  conv_lhs => rw [← complete (toMat a n O)]
  conv_rhs => rw [← complete (toMat a n O)]
  rw [map_sum, padR_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, padR_smul, padL_apply, Fv, toMat_emb_tpv (by omega), padR_tpv]

lemma TcU_zero_iter {r : ℕ} {s : ℕ} (n : ℕ) :
    ((symGate s 0).TcU)^[n] = (Tc (s := s) (d := d) (r := r) Finset.univ)^[n] := by
  have : (symGate s 0).TcU = Tc (s := s) (d := d) (r := r) Finset.univ := funext (TcU_zero (s := s))
  rw [this]

/-- lem:column, coefficient `m ≥ 0`, in the finite-volume form: with `R = R₀ - 1` and `O` supported in
`[-R, 0]`, `⟨O, T_s^n 𝖲^m 𝗑⟩ = d^{-(R+1+(m+1))} Tr((padR (m+1) O)^* 𝒯^n (xcur q (R+m) (R+m+1)))`
on `I_m = [-R, m+1]` (`𝒯 = Tc univ`). -/
theorem inner_column_colCoef {s R : ℕ} (m : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) {O : Hs d}
    (hO : O ∈ HL (Iv (-(R : ℤ)) (R + 1))) (n : ℕ) :
    ⟪O, ((symGate s 0).Trow ^ n) (Sh (m : ℤ) (xv q))⟫_ℂ
      = ((d : ℂ) ^ (R + 1 + (m + 1)))⁻¹ * trace ((padR (m + 1) (toMat (-(R : ℤ)) (R + 1) O))ᴴ
          * (Tc (s := s) Finset.univ)^[n] (xcur q ⟨R + m, by omega⟩ ⟨R + m + 1, by omega⟩)) := by
  have hOI : O ∈ HL (Iv (-(R : ℤ)) (R + 1 + (m + 1))) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) hO
  have hxI : Sh (m : ℤ) (xv q) ∈ HL (Iv (-(R : ℤ)) (R + 1 + (m + 1))) := by
    unfold xv; rw [Sh_emb, zero_add]
    exact HL_mono (fun y hy => by
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) (emb_mem _ _)
  rw [← toMat_eq_padR (m + 1) hO, ← toMat_Sh_xv (L := R + 1 + (m + 1)) (o := R + m) (by omega)
    (-(R : ℤ)) m (by push_cast; ring), ← TcU_zero_iter]
  conv_lhs => rw [← emb_eq_of_mem hOI, ← emb_eq_of_mem hxI]
  exact (symGate _ 0).inner_Trow_pow_emb _ _ _ n

/-- lem:column, coefficient `m = -1`, in the finite-volume form: on `[-R, 1]` (`padR 1`) with the bond at
the Lean sites `R-1, R`. -/
theorem inner_column_colCoefM1 {s R : ℕ} (hR : 1 ≤ R) (q : Matrix (Fin d) (Fin d) ℂ) {O : Hs d}
    (hO : O ∈ HL (Iv (-(R : ℤ)) (R + 1))) (n : ℕ) :
    ⟪O, ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ
      = ((d : ℂ) ^ (R + 1 + 1))⁻¹ * trace ((padR 1 (toMat (-(R : ℤ)) (R + 1) O))ᴴ
          * (Tc (s := s) Finset.univ)^[n] (xcur q ⟨R - 1, by omega⟩ ⟨R, by omega⟩)) := by
  have hOI : O ∈ HL (Iv (-(R : ℤ)) (R + 1 + 1)) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) hO
  have hxI : Sh (-1) (xv q) ∈ HL (Iv (-(R : ℤ)) (R + 1 + 1)) := by
    unfold xv; rw [Sh_emb, zero_add]
    exact HL_mono (fun y hy => by
      simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast at hy ⊢; omega) (emb_mem _ _)
  have hx := toMat_Sh_xv (d := d) (L := R + 1 + 1) (o := R - 1) (by omega) (-(R : ℤ)) (-1)
    (by push_cast [Nat.cast_sub hR]; ring) q
  rw [show (⟨R - 1 + 1, by omega⟩ : Fin (R + 1 + 1)) = ⟨R, by omega⟩ from Fin.ext (by simp; omega)]
    at hx
  rw [← toMat_eq_padR 1 hO, ← hx, ← TcU_zero_iter]
  conv_lhs => rw [← emb_eq_of_mem hOI, ← emb_eq_of_mem hxI]
  exact (symGate _ 0).inner_Trow_pow_emb _ _ _ n

/-- `inner_column_colCoef` for `O = emb_{[-R,0]} M` given by its matrix `M` on Lean sites `0..R`. -/
theorem inner_column_colCoef_emb {s R : ℕ} (m : ℕ) (q : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (n : ℕ) :
    ⟪emb (-(R : ℤ)) (R + 1) M, ((symGate s 0).Trow ^ n) (Sh (m : ℤ) (xv q))⟫_ℂ
      = ((d : ℂ) ^ (R + 1 + (m + 1)))⁻¹ * trace ((padR (m + 1) M)ᴴ
          * (Tc (s := s) Finset.univ)^[n] (xcur q ⟨R + m, by omega⟩ ⟨R + m + 1, by omega⟩)) := by
  rw [inner_column_colCoef m q (emb_mem _ M) n, toMat_emb]

/-- `inner_column_colCoefM1` for `O = emb_{[-R,0]} M`. -/
theorem inner_column_colCoefM1_emb {s R : ℕ} (hR : 1 ≤ R) (q : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (n : ℕ) :
    ⟪emb (-(R : ℤ)) (R + 1) M, ((symGate s 0).Trow ^ n) (Sh (-1) (xv q))⟫_ℂ
      = ((d : ℂ) ^ (R + 1 + 1))⁻¹ * trace ((padR 1 M)ᴴ
          * (Tc (s := s) Finset.univ)^[n] (xcur q ⟨R - 1, by omega⟩ ⟨R, by omega⟩)) := by
  rw [inner_column_colCoefM1 hR q (emb_mem _ M) n, toMat_emb]

end Kpz.Rows
