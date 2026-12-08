import Kpz.Rows.Gate
import Kpz.Fibre.Op

/-!
# The row of an arbitrary unitary gate on `ℋ` and its fibres

The row `T = T_G` of a unitary gate `G` on `Aux ⊗ ℂ^d` (eq:row-def) is defined by its
matrix elements on words, `⟨f_{w'}, T f_w⟩ = (τ_A ⊗ τ)(f_{w'}^* U^*(1 ⊗ f_w) U)`, computed on any
interval containing both supports. Its value is `τ_A` of the transfer-matrix chain `G.chn` of
`Kpz/Rows/Gate.lean`. For a two-eigenvalue Lax family, `T_{s,u}` is the row of the
gate `R_s(u)` (def:lax-family (R1)); lem:row-basic uses only unitarity and the
locality of the gates (proof of thm:lax-family), so it holds for every unitary gate.

* `G.coef_eq`: independence of the interval (lem:row-basic (i), first half).
* `G.Trow`: the contraction on `ℋ` with these matrix elements (lem:row-basic (i)).
* lem:row-basic (ii)–(v): `Trow_Sh`, `Trow_one`, `tau_Trow`, `TrowA_one`, `Trow_mem_Iic`,
  `TrowA_mem_Ici`, `EL_Trow`, `EL_TrowA`, and the finite-volume form `inner_Trow_emb`.
* `G.Tf k = T(k)`: the fibre of the row at `k` (sec:rows, after lem:row-K), with `‖T(k)‖ ≤ 1` (`norm_Tf_le`).

* lem:row-powers in `ℋ` form: `toMat_Trow_pow`, `EL_Trow_pow`, `EL_Trow_Trow`,
  `inner_Trow_pow_emb`; `row_def` is eq:row-def with the normalized traces written out.

**Departure from the manuscript.** The manuscript defines `T` on local operators and extends by
density. Here `T` is defined on all of `ℓ²` directly by its matrix (`(T v)(w') = ⟨col_{w'}, v⟩`);
its values on local operators are then the eq:row-def expression (`inner_Trow_emb`, `row_def`).
The stacked auxiliary form `Aux^{⊗n}` of lem:row-powers is not formalized; the `ℋ`-level content
`E_I T^n O = 𝒯_I^n E_I O` is (`EL_Trow_pow`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.Setting

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]
variable (G : Gate α d)

/-! ### The transfer-matrix value on an interval -/

/-- The value of eq:row-def for `F = f_{w'}`, `O = f_w` on the interval `[a, a+k)`. -/
def cv (w' w : Word d) (a : ℤ) (k : ℕ) : ℂ := tauA (G.chn (lin w) (lout w') a k 1)

lemma cv_succ_right {w' w : Word d} {a : ℤ} {k : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') : G.cv w' w a (k + 1) = G.cv w' w a k := by
  have hx : a + (k : ℤ) ∉ Iv a k := by simp only [Iv, Set.mem_setOf_eq]; omega
  unfold cv
  rw [G.chn_ext_right _ _ a k (lin_of_eq_zero (apply_eq_zero_of_suppIn hw hx))
    (lout_of_eq_zero (apply_eq_zero_of_suppIn hw' hx))]

lemma cv_succ_left {w' w : Word d} {a : ℤ} {k : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') : G.cv w' w (a - 1) (k + 1) = G.cv w' w a k := by
  have hx : a - 1 ∉ Iv a k := by simp only [Iv, Set.mem_setOf_eq]; omega
  unfold cv
  exact G.tauA_chn_ext_left _ _ a k 1 (lin_of_eq_zero (apply_eq_zero_of_suppIn hw hx))
    (lout_of_eq_zero (apply_eq_zero_of_suppIn hw' hx))

lemma cv_add_right {w' w : Word d} {a : ℤ} {k : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') : ∀ m : ℕ, G.cv w' w a (k + m) = G.cv w' w a k
  | 0 => rfl
  | m + 1 => by
    have hs : Iv a k ⊆ Iv a (k + m) := Iv_subset le_rfl (by push_cast; omega)
    rw [← add_assoc, G.cv_succ_right (hw.mono hs) (hw'.mono hs), cv_add_right hw hw' m]

lemma cv_sub_left {w' w : Word d} {a : ℤ} {k : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') : ∀ n : ℕ, G.cv w' w (a - n) (k + n) = G.cv w' w a k
  | 0 => by simp
  | n + 1 => by
    have hs : Iv a k ⊆ Iv (a - n) (k + n) := Iv_subset (by omega) (by push_cast; omega)
    have e : a - ((n + 1 : ℕ) : ℤ) = a - n - 1 := by push_cast; ring
    rw [e, ← add_assoc, G.cv_succ_left (hw.mono hs) (hw'.mono hs), cv_sub_left hw hw' n]

/-- Enlarging a covering interval does not change the value. -/
lemma cv_mono {w' w : Word d} {a a' : ℤ} {k k' : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') (h1 : a' ≤ a) (h2 : a + k ≤ a' + k') :
    G.cv w' w a' k' = G.cv w' w a k := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a' = a - n := ⟨(a - a').toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k' = k + n + m := ⟨k' - k - n, by omega⟩
  have hs : Iv a k ⊆ Iv (a - n) (k + n) := Iv_subset (by omega) (by push_cast; omega)
  rw [G.cv_add_right (hw.mono hs) (hw'.mono hs) m, G.cv_sub_left hw hw' n]

/-! ### The matrix elements of the row -/

/-- `⟨f_{w'}, T f_w⟩` (eq:row-def), evaluated on `[-N, N]`, `N = max (bd w) (bd w')`. -/
def coef (w' w : Word d) : ℂ :=
  G.cv w' w (-((max (Kpz.Setting.bd w) (Kpz.Setting.bd w') : ℕ) : ℤ))
    (2 * max (Kpz.Setting.bd w) (Kpz.Setting.bd w') + 1)

/-- **lem:row-basic (i)**, first half: eq:row-def does not depend on the covering interval. -/
theorem coef_eq {w' w : Word d} {a : ℤ} {k : ℕ} (hw : SuppIn (Iv a k) w)
    (hw' : SuppIn (Iv a k) w') : G.coef w' w = G.cv w' w a k := by
  have h0 := suppIn_bd w (le_max_left (Kpz.Setting.bd w) (Kpz.Setting.bd w'))
  have h0' := suppIn_bd w' (le_max_right (Kpz.Setting.bd w) (Kpz.Setting.bd w'))
  unfold coef
  set N := max (Kpz.Setting.bd w) (Kpz.Setting.bd w')
  obtain ⟨a1, ha1, ha1'⟩ : ∃ a1 : ℤ, a1 ≤ a ∧ a1 ≤ -(N : ℤ) :=
    ⟨min a (-(N : ℤ)), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨k1, hk1, hk1'⟩ : ∃ k1 : ℕ, a + k ≤ a1 + k1 ∧
      -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) ≤ a1 + k1 :=
    ⟨(a + k - a1).toNat + (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - a1).toNat, by push_cast; omega,
      by push_cast; omega⟩
  rw [← G.cv_mono h0 h0' ha1' hk1', G.cv_mono hw hw' ha1 hk1]

/-- On a covering interval `I = [a, a+r)` the value is the finite-volume matrix element. -/
theorem cv_eq_cf {w' w : Word d} {a : ℤ} {r : ℕ} (hw : SuppIn (Iv a r) w)
    (hw' : SuppIn (Iv a r) w') :
    G.cv w' w a r = cf (rst a r w') (G.TcU (Fv (rst a r w))) := by
  rw [G.cf_TcU]
  unfold cv
  have h := G.chn_shift (ext1 fun j : Fin r => fL (rst a r w j))
    (ext1 fun j : Fin r => (fL (rst a r w' j))ᴴ) a r 0 1
  rw [zero_add] at h
  rw [lin_eq_ext1 hw, lout_eq_ext1 hw', h]

theorem coef_eq_cf {w' w : Word d} {a : ℤ} {r : ℕ} (hw : SuppIn (Iv a r) w)
    (hw' : SuppIn (Iv a r) w') :
    G.coef w' w = cf (rst a r w') (G.TcU (Fv (rst a r w))) := by
  rw [G.coef_eq hw hw', G.cv_eq_cf hw hw']

/-- Translation invariance of the matrix elements. -/
theorem coef_shW (n : ℤ) (w' w : Word d) : G.coef (shW n w') (shW n w) = G.coef w' w := by
  have h0 := suppIn_bd w (le_max_left (Kpz.Setting.bd w) (Kpz.Setting.bd w'))
  have h0' := suppIn_bd w' (le_max_right (Kpz.Setting.bd w) (Kpz.Setting.bd w'))
  rw [G.coef_eq h0 h0', G.coef_eq (suppIn_shW h0 n) (suppIn_shW h0' n)]
  unfold cv
  have hl : lin (shW n w) = fun x => lin w (x - n) := funext fun x => by rw [lin, lin, shW_apply]
  have ho : lout (shW n w') = fun x => lout w' (x - n) :=
    funext fun x => by rw [lout, lout, shW_apply]
  rw [hl, ho, G.chn_shift]

/-- `⟨f_{w'}, T 1⟩ = [w' = 0]`. -/
lemma coef_zero_right (w' : Word d) : G.coef w' 0 = if w' = 0 then 1 else 0 := by
  have h0 := suppIn_bd w' le_rfl
  have hz : SuppIn (Iv (-(Kpz.Setting.bd w' : ℤ)) (2 * Kpz.Setting.bd w' + 1)) (0 : Word d) := by
    intro x hx; simp at hx
  rw [G.coef_eq_cf hz h0]
  have e : rst (-(Kpz.Setting.bd w' : ℤ)) (2 * Kpz.Setting.bd w' + 1) (0 : Word d) = 0 := rfl
  rw [e, Fv_zero, G.TcU_one, ← Fv_zero, cf_Fv]
  by_cases h : w' = 0
  · rw [if_pos ((rst_eq_zero_iff h0).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((rst_eq_zero_iff h0).1 h')), if_neg h]

/-- `⟨1, T f_w⟩ = [w = 0]`. -/
lemma coef_zero_left (w : Word d) : G.coef 0 w = if w = 0 then 1 else 0 := by
  have h0 := suppIn_bd w le_rfl
  have hz : SuppIn (Iv (-(Kpz.Setting.bd w : ℤ)) (2 * Kpz.Setting.bd w + 1)) (0 : Word d) := by
    intro x hx; simp at hx
  rw [G.coef_eq_cf h0 hz]
  have e : rst (-(Kpz.Setting.bd w : ℤ)) (2 * Kpz.Setting.bd w + 1) (0 : Word d) = 0 := rfl
  rw [e, G.cf_TcU_TcA, Fv_zero, G.TcA_one, ← Fv_zero, cf_Fv]
  by_cases h : w = 0
  · rw [if_pos ((rst_eq_zero_iff h0).2 h), if_pos h, map_one]
  · rw [if_neg (fun h' => h ((rst_eq_zero_iff h0).1 h')), if_neg h, map_zero]

/-! ### Vanishing of matrix elements (lem:row-basic (iii)–(v)) -/

/-- If `F` is supported in `[a, ∞)` and the leftmost letter of `O` is left of `a`, then
`⟨F, T O⟩ = 0` (proof of lem:row-basic (iv)). -/
theorem coef_eq_zero_left {a : ℤ} {w' w : Word d} (hw' : SuppIn (Set.Ici a) w')
    (hw : ¬ SuppIn (Set.Ici a) w) : G.coef w' w = 0 := by
  have hne := support_nonempty_of hw
  set y := w.support.min' hne with hy_def
  have hy : w y ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ _)
  have hya : y < a := by
    by_contra h; push_neg at h
    exact hw fun x hx => le_trans h (Finset.min'_le _ _ (Finset.mem_coe.1 hx))
  set N := max (Kpz.Setting.bd w) (Kpz.Setting.bd w')
  have hN : Kpz.Setting.bd w ≤ N := le_max_left _ _
  have hN' : Kpz.Setting.bd w' ≤ N := le_max_right _ _
  have hyN := (natAbs_le_bd (Finset.min'_mem w.support hne)).trans hN
  have hc : SuppIn (Iv y ((N - y).toNat + 1)) w := by
    intro x hx
    have h1 : y ≤ x := Finset.min'_le _ _ (Finset.mem_coe.1 hx)
    have h2 := (natAbs_le_bd (Finset.mem_coe.1 hx)).trans hN
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  have hc' : SuppIn (Iv y ((N - y).toNat + 1)) w' := by
    intro x hx
    have h1 : a ≤ x := hw' hx
    have h2 := (natAbs_le_bd (Finset.mem_coe.1 hx)).trans hN'
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  rw [G.coef_eq hc hc', cv, G.chn_succ_left]
  have hl : lout w' y = 1 :=
    lout_of_eq_zero (apply_eq_zero_of_suppIn hw' (by simp only [Set.mem_Ici]; omega))
  rw [hl, G.tauA_Phi, lin, trace_fL_of_ne hy, mul_zero, zero_mul]

/-- If `O` is supported in `(-∞, c]` and `F` has a letter right of `c`, then `⟨F, T O⟩ = 0`
(proof of lem:row-basic (iii)). -/
theorem coef_eq_zero_right {c : ℤ} {w' w : Word d} (hw : SuppIn (Set.Iic c) w)
    (hw' : ¬ SuppIn (Set.Iic c) w') : G.coef w' w = 0 := by
  have hne := support_nonempty_of hw'
  set y := w'.support.max' hne with hy_def
  have hy : w' y ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)
  have hyc : c < y := by
    by_contra h; push_neg at h
    exact hw' fun x hx => le_trans (Finset.le_max' _ _ (Finset.mem_coe.1 hx)) h
  set N := max (Kpz.Setting.bd w) (Kpz.Setting.bd w')
  have hN : Kpz.Setting.bd w ≤ N := le_max_left _ _
  have hN' : Kpz.Setting.bd w' ≤ N := le_max_right _ _
  have hyN := (natAbs_le_bd (Finset.max'_mem w'.support hne)).trans hN'
  have hc : SuppIn (Iv (-(N : ℤ)) ((y + N).toNat + 1)) w := by
    intro x hx
    have h1 : x ≤ c := hw hx
    have h2 := (natAbs_le_bd (Finset.mem_coe.1 hx)).trans hN
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  have hc' : SuppIn (Iv (-(N : ℤ)) ((y + N).toNat + 1)) w' := by
    intro x hx
    have h1 : x ≤ y := Finset.le_max' _ _ (Finset.mem_coe.1 hx)
    have h2 := (natAbs_le_bd (Finset.mem_coe.1 hx)).trans hN'
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  rw [G.coef_eq hc hc', cv, chn]
  have e : -(N : ℤ) + (((y + N).toNat : ℕ) : ℤ) = y := by omega
  have hl : lin w y = 1 :=
    lin_of_eq_zero (apply_eq_zero_of_suppIn hw (by simp only [Set.mem_Iic]; omega))
  rw [e, hl, G.Phi_one_one, lout, trace_conjTranspose, trace_fL_of_ne hy, star_zero, mul_zero,
    G.chn_smul, zero_smul]
  unfold tauA; simp

/-! ### Finite-volume sums and the contraction bound -/

lemma sum_coef_wds {a : ℤ} {r : ℕ} (x : Hs d) {w' : Word d} (hw' : SuppIn (Iv a r) w') :
    ∑ w ∈ wds a r, G.coef w' w * x w = cf (rst a r w') (G.TcU (toMat a r x)) := by
  rw [wds, Finset.sum_image (fun v _ v' _ h => wd_injective a h)]
  unfold toMat
  rw [G.TcU_sum, cf_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [G.TcU_smul, cf_smul, G.coef_eq_cf (wd_supp a v) hw', rst_wd, mul_comm]

lemma sum_conj_coef_wds {a : ℤ} {r : ℕ} (y : Hs d) {w : Word d} (hw : SuppIn (Iv a r) w) :
    ∑ w' ∈ wds a r, y w' * conj (G.coef w' w) = cf (rst a r w) (G.TcA (toMat a r y)) := by
  rw [wds, Finset.sum_image (fun v _ v' _ h => wd_injective a h)]
  unfold toMat
  rw [G.TcA_sum, cf_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [G.TcA_smul, cf_smul, G.coef_eq_cf hw (wd_supp a v'), rst_wd, G.cf_TcU_TcA,
    Complex.conj_conj]

/-- The basic estimate: the contraction bound for the finite adjoint channel. -/
theorem sum_bound (S W : Finset (Word d)) (c : Word d → ℂ) :
    ∑ w ∈ W, ‖∑ w' ∈ S, c w' * conj (G.coef w' w)‖ ^ 2 ≤ ∑ w' ∈ S, ‖c w'‖ ^ 2 := by
  classical
  set N : ℕ := (S ∪ W).sup Kpz.Setting.bd
  have hN : ∀ w ∈ S ∪ W, SuppIn (Iv (-(N : ℤ)) (2 * N + 1)) w :=
    fun w hw => suppIn_bd w (Finset.le_sup hw)
  set a : ℤ := -(N : ℤ)
  set r : ℕ := 2 * N + 1
  let y : Hs d := ∑ w' ∈ S, c w' • ew w'
  have hy : ∀ w, (y : Word d → ℂ) w = if w ∈ S then c w else 0 := fun w => by
    rw [← inner_ew_left, inner_sum]
    simp_rw [inner_smul_right, inner_ew_ew, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hS : S ⊆ wds a r := fun w hw => mem_wds.2 (hN w (Finset.mem_union_left _ hw))
  have hyI : y ∈ HL (Iv a r) := fun w hw => by
    rw [hy, if_neg]; intro hwS; exact hw (mem_wds.1 (hS hwS))
  have hyn : ‖y‖ ^ 2 = ∑ w' ∈ S, ‖c w'‖ ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun w hw => by rw [hy, if_pos hw]
    · intro w hw; rw [hy, if_neg hw, norm_zero]; norm_num
  have hsum : ∀ w ∈ W, ∑ w' ∈ S, c w' * conj (G.coef w' w)
      = (emb a r (G.TcA (toMat a r y)) : Word d → ℂ) w := by
    intro w hw
    have hwI := hN w (Finset.mem_union_right _ hw)
    rw [emb_apply_of _ hwI, ← G.sum_conj_coef_wds y hwI,
      ← Finset.sum_subset hS (fun w' _ hw' => by rw [hy, if_neg hw', zero_mul])]
    exact Finset.sum_congr rfl fun w' hw' => by rw [hy, if_pos hw']
  calc ∑ w ∈ W, ‖∑ w' ∈ S, c w' * conj (G.coef w' w)‖ ^ 2
      = ∑ w ∈ W, ‖(emb a r (G.TcA (toMat a r y)) : Word d → ℂ) w‖ ^ 2 :=
        Finset.sum_congr rfl fun w hw => by rw [hsum w hw]
    _ ≤ ‖emb a r (G.TcA (toMat a r y))‖ ^ 2 := sum_le_norm_sq _ _
    _ = nrmA (G.TcA (toMat a r y)) ^ 2 := by rw [norm_emb]
    _ ≤ nrmA (toMat a r y) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (G.nrmA_TcA_le _) 2
    _ = ‖y‖ ^ 2 := by rw [← norm_emb a, emb_eq_of_mem hyI]
    _ = ∑ w' ∈ S, ‖c w'‖ ^ 2 := hyn

/-! ### Columns and the row operator -/

/-- The column `w ↦ \overline{⟨f_{w'}, T f_w⟩}`; it is `T^* f_{w'}`. -/
def colF (w' : Word d) : Word d → ℂ := fun w => conj (G.coef w' w)

lemma colF_mem (w' : Word d) : Memℓp (G.colF w') 2 :=
  memℓp2 _ 1 fun W => by
    have h := G.sum_bound {w'} W (fun _ => 1)
    simp only [Finset.sum_singleton, one_mul, norm_one, one_pow] at h
    exact h

/-- The column of the output word `w'`. -/
def col (w' : Word d) : Hs d := ⟨G.colF w', G.colF_mem w'⟩

lemma col_apply (w' w : Word d) : (G.col w' : Word d → ℂ) w = conj (G.coef w' w) := rfl

lemma sum_inner_col_le (v : Hs d) (S : Finset (Word d)) :
    ∑ w' ∈ S, ‖⟪G.col w', v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set c : Word d → ℂ := fun w' => ⟪G.col w', v⟫_ℂ with hc
  set X : ℝ := ∑ w' ∈ S, ‖c w'‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let z : Hs d := ∑ w' ∈ S, c w' • G.col w'
  have hz : ∀ w, (z : Word d → ℂ) w = ∑ w' ∈ S, c w' * conj (G.coef w' w) := fun w => by
    rw [← inner_ew_left, inner_sum]
    simp_rw [inner_smul_right, inner_ew_left, col_apply]
  have hzn : ‖z‖ ≤ Real.sqrt X := norm_le_of_sums z (Real.sqrt_nonneg _) fun W => by
    rw [Real.sq_sqrt hX0]; simp_rw [hz]; exact G.sum_bound S W c
  have hin : ⟪z, v⟫_ℂ = (X : ℂ) := by
    rw [sum_inner]; simp_rw [inner_smul_left]
    rw [hX]; push_cast
    exact Finset.sum_congr rfl fun w' _ => Complex.conj_mul' _
  have hXle : X ≤ Real.sqrt X * ‖v‖ := by
    have h1 : ‖⟪z, v⟫_ℂ‖ ≤ ‖z‖ * ‖v‖ := norm_inner_le_norm z v
    rw [hin, Complex.norm_real, Real.norm_of_nonneg hX0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hzn (norm_nonneg v))
  rcases (Real.sqrt_nonneg X).eq_or_lt with h | h
  · have : X = 0 := by rw [← Real.sq_sqrt hX0, ← h]; ring
    rw [this]; positivity
  · have h2 : Real.sqrt X ≤ ‖v‖ := by
      refine le_of_mul_le_mul_left ?_ h
      rw [Real.mul_self_sqrt hX0]; exact hXle
    calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX0).symm
      _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- The vector `w' ↦ ⟨col_{w'}, v⟩ = ∑_w ⟨f_{w'}, T f_w⟩ v_w`. -/
def TrowF (v : Hs d) : Hs d :=
  ⟨fun w' => ⟪G.col w', v⟫_ℂ, memℓp2 _ (‖v‖ ^ 2) (G.sum_inner_col_le v)⟩

/-- **The transfer row** `T_G` on `ℋ` (eq:row-def, lem:row-basic (i)): the bounded operator with
matrix elements `⟨f_{w'}, T f_w⟩ = G.coef w' w`, of norm at most `1`. -/
def Trow : Hs d →L[ℂ] Hs d :=
  LinearMap.mkContinuous
    { toFun := G.TrowF
      map_add' := fun v v' => by
        refine ext_coef fun w' => ?_
        show ⟪G.col w', v + v'⟫_ℂ = ⟪G.col w', v⟫_ℂ + ⟪G.col w', v'⟫_ℂ
        rw [inner_add_right]
      map_smul' := fun c v => by
        refine ext_coef fun w' => ?_
        show ⟪G.col w', c • v⟫_ℂ = c • ⟪G.col w', v⟫_ℂ
        rw [inner_smul_right, smul_eq_mul] }
    1 (fun v => by
      rw [one_mul]
      exact norm_le_of_sums _ (norm_nonneg v) fun S => G.sum_inner_col_le v S)

lemma Trow_apply (v : Hs d) (w' : Word d) : (G.Trow v : Word d → ℂ) w' = ⟪G.col w', v⟫_ℂ := rfl

/-- `‖T‖ ≤ 1` (lem:row-basic (i)). -/
theorem norm_Trow_le : ‖G.Trow‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The matrix elements of `T` are those of eq:row-def. -/
theorem norm_Trow_apply_le (v : Hs d) : ‖G.Trow v‖ ≤ ‖v‖ := by
  have h := G.Trow.le_opNorm v
  exact h.trans (by have := G.norm_Trow_le; nlinarith [norm_nonneg v])

theorem Trow_ew (w w' : Word d) : (G.Trow (ew w) : Word d → ℂ) w' = G.coef w' w := by
  rw [Trow_apply, inner_ew_right, col_apply, Complex.conj_conj]

theorem inner_ew_Trow_ew (w w' : Word d) : ⟪ew w', G.Trow (ew w)⟫_ℂ = G.coef w' w := by
  rw [inner_ew_left, G.Trow_ew]

/-- The adjoint row `T^*`. -/
def TrowA : Hs d →L[ℂ] Hs d := ContinuousLinearMap.adjoint G.Trow

lemma TrowA_apply (v : Hs d) (w : Word d) :
    (G.TrowA v : Word d → ℂ) w = ⟪G.Trow (ew w), v⟫_ℂ := by
  rw [← inner_ew_left, TrowA, ContinuousLinearMap.adjoint_inner_right]

lemma inner_TrowA (x v : Hs d) : ⟪x, G.TrowA v⟫_ℂ = ⟪G.Trow x, v⟫_ℂ := by
  rw [TrowA, ContinuousLinearMap.adjoint_inner_right]

/-- The matrix elements of `T^*`: `⟨f_w, T^* f_{w'}⟩ = \overline{⟨f_{w'}, T f_w⟩}`. -/
theorem TrowA_ew (w w' : Word d) :
    (G.TrowA (ew w') : Word d → ℂ) w = conj (G.coef w' w) := by
  rw [G.TrowA_apply, inner_ew_right, G.Trow_ew]

/-! ### lem:row-basic (ii) -/

lemma Sh_col (n : ℤ) (w' : Word d) : Sh (-n) (G.col w') = G.col (shW (-n) w') := by
  refine ext_coef fun w => ?_
  rw [Sh_apply, neg_neg, col_apply, col_apply, ← G.coef_shW (-n) w' (shW n w), shW_add,
    neg_add_cancel, shW_zero]

/-- **lem:row-basic (ii)**: `T 𝖲 = 𝖲 T`. -/
theorem Trow_Sh (n : ℤ) (v : Hs d) : G.Trow (Sh n v) = Sh n (G.Trow v) := by
  refine ext_coef fun w' => ?_
  rw [Trow_apply, inner_Sh, Sh_col, Sh_apply, Trow_apply]

lemma col_zero : G.col (0 : Word d) = Setting.one := by
  refine ext_coef fun w => ?_
  rw [col_apply, coef_zero_left, Setting.one, ew_apply]
  split_ifs <;> simp

/-- **lem:row-basic (ii)**: `T 1 = 1`. -/
theorem Trow_one : G.Trow (Setting.one : Hs d) = Setting.one := by
  refine ext_coef fun w' => ?_
  rw [Setting.one, Trow_ew, coef_zero_right, ew_apply]

/-- **lem:row-basic (ii)**: `τ(T v) = τ(v)`. -/
theorem tau_Trow (v : Hs d) : tau (G.Trow v) = tau v := by
  rw [tau, Trow_apply, col_zero, Setting.one, inner_ew_left]; rfl

/-- **lem:row-basic (ii)**: `T^* 1 = 1`. -/
theorem TrowA_one : G.TrowA (Setting.one : Hs d) = Setting.one := by
  refine ext_coef fun w => ?_
  rw [TrowA_apply, Setting.one, inner_ew_right, Trow_ew, coef_zero_left, ew_apply]
  split_ifs <;> simp

theorem tau_TrowA (v : Hs d) : tau (G.TrowA v) = tau v := by
  rw [tau, TrowA_apply, ← Setting.one, Trow_one, Setting.one, inner_ew_left]; rfl

/-- `T` and `T^*` preserve `ℋ_0`. -/
theorem Trow_mem_H0 {v : Hs d} (hv : v ∈ H0) : G.Trow v ∈ H0 := by
  rw [mem_H0] at hv ⊢; have := G.tau_Trow v; rw [tau, tau] at this; rw [this, hv]

theorem TrowA_mem_H0 {v : Hs d} (hv : v ∈ H0) : G.TrowA v ∈ H0 := by
  rw [mem_H0] at hv ⊢; have := G.tau_TrowA v; rw [tau, tau] at this; rw [this, hv]

/-- `T^*` commutes with translations. -/
theorem TrowA_Sh (n : ℤ) (v : Hs d) : G.TrowA (Sh n v) = Sh n (G.TrowA v) := by
  refine ext_coef fun w => ?_
  rw [TrowA_apply, Sh_apply, TrowA_apply, inner_Sh, ← Trow_Sh, Sh_ew]

/-! ### lem:row-basic (iii)–(v) -/

/-- **lem:row-basic (iii)**: `T ℋ_{(-∞,c]} ⊂ ℋ_{(-∞,c]}`. -/
theorem Trow_mem_Iic {c : ℤ} {x : Hs d} (hx : x ∈ HL (Set.Iic c)) :
    G.Trow x ∈ HL (Set.Iic c) := by
  intro w' hw'
  rw [Trow_apply]
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases hw : SuppIn (Set.Iic c) w
  · left; rw [col_apply, G.coef_eq_zero_right hw hw', map_zero]
  · right; exact hx w hw

/-- **lem:row-basic (v)**: `T^* ℋ_{[c,∞)} ⊂ ℋ_{[c,∞)}`. -/
theorem TrowA_mem_Ici {a : ℤ} {x : Hs d} (hx : x ∈ HL (Set.Ici a)) :
    G.TrowA x ∈ HL (Set.Ici a) := by
  intro w hw
  rw [TrowA_apply]
  refine inner_eq_zero_of _ _ fun w' => ?_
  by_cases hw' : SuppIn (Set.Ici a) w'
  · left; rw [Trow_ew, G.coef_eq_zero_left hw' hw]
  · right; exact hx w' hw'

/-- **lem:row-basic (iv)**: `E_I T O = 𝒯_I E_I O` for `I = [a, a+r-1]`, `O ∈ ℋ_{(-∞, a+r-1]}`. -/
theorem EL_Trow {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Iic (a + r - 1))) :
    EL (Iv a r) (G.Trow x) = emb a r (G.TcU (toMat a r x)) := by
  refine ext_coef fun w' => ?_
  by_cases hw' : SuppIn (Iv a r) w'
  · rw [EL, cproj_apply_pos _ hw', emb_apply_of _ hw', ← G.sum_coef_wds x hw', Trow_apply,
      inner_eq_sum_of _ _ (wds a r)]
    · exact Finset.sum_congr rfl fun w _ => by rw [col_apply, Complex.conj_conj]
    · intro w hw
      by_cases h1 : SuppIn (Set.Iic (a + r - 1)) w
      · left
        rw [col_apply, G.coef_eq_zero_left (a := a) (hw'.mono (Iv_subset_Ici a r)) ?_, map_zero]
        intro h2
        refine hw (mem_wds.2 fun x hx => ?_)
        have e1 := h2 hx; have e2 := h1 hx
        simp only [Set.mem_Ici, Set.mem_Iic] at e1 e2
        simp only [Iv, Set.mem_setOf_eq]; omega
      · right; exact hx w h1
  · rw [EL, cproj_apply_neg _ hw', emb_apply_out _ _ hw']

/-- **lem:row-basic (v)**: `E_I T^* O = τ_A(U_I(1 ⊗ E_I O)U_I^*)` for `O ∈ ℋ_{[a,∞)}`. -/
theorem EL_TrowA {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Ici a)) :
    EL (Iv a r) (G.TrowA x) = emb a r (G.TcA (toMat a r x)) := by
  refine ext_coef fun w => ?_
  by_cases hw : SuppIn (Iv a r) w
  · rw [EL, cproj_apply_pos _ hw, emb_apply_of _ hw, ← G.sum_conj_coef_wds x hw, TrowA_apply,
      inner_eq_sum_of _ _ (wds a r)]
    · exact Finset.sum_congr rfl fun w' _ => by rw [Trow_ew, mul_comm]
    · intro w' hw'
      by_cases h1 : SuppIn (Set.Ici a) w'
      · left
        rw [Trow_ew, G.coef_eq_zero_right (c := a + r - 1) (hw.mono (Iv_subset_Iic a r)) ?_]
        intro h2
        refine hw' (mem_wds.2 fun x hx => ?_)
        have e1 := h1 hx; have e2 := h2 hx
        simp only [Set.mem_Ici, Set.mem_Iic] at e1 e2
        simp only [Iv, Set.mem_setOf_eq]; omega
      · right; exact hx w' h1
  · rw [EL, cproj_apply_neg _ hw, emb_apply_out _ _ hw]

theorem toMat_Trow {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Iic (a + r - 1))) :
    toMat a r (G.Trow x) = G.TcU (toMat a r x) := by
  rw [← toMat_EL, G.EL_Trow hx, toMat_emb]

theorem toMat_TrowA {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Ici a)) :
    toMat a r (G.TrowA x) = G.TcA (toMat a r x) := by
  rw [← toMat_EL, G.EL_TrowA hx, toMat_emb]

/-- For `F, O ∈ Alg_I`: `⟨F, T O⟩ = ⟨F, 𝒯_I O⟩` (eq:row-def on local operators). -/
theorem inner_Trow_emb {r : ℕ} (a : ℤ) (F O : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r F, G.Trow (emb a r O)⟫_ℂ = ((d : ℂ) ^ r)⁻¹ * trace (Fᴴ * G.TcU O) := by
  rw [inner_emb_left, G.toMat_Trow (emb_mem_Iic a r O), toMat_emb, inner_emb]

theorem inner_TrowA_emb {r : ℕ} (a : ℤ) (F O : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r F, G.TrowA (emb a r O)⟫_ℂ = ((d : ℂ) ^ r)⁻¹ * trace (Fᴴ * G.TcA O) := by
  rw [inner_emb_left, G.toMat_TrowA (emb_mem_Ici a r O), toMat_emb, inner_emb]

/-- **eq:row-def**: for `F, O ∈ Alg_I`,
`⟨F, T O⟩ = (τ_A ⊗ τ)(F^* U_I^*(1 ⊗ O) U_I)` (normalized traces). -/
theorem row_def {r : ℕ} (a : ℤ) (F O : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r F, G.Trow (emb a r O)⟫_ℂ
      = ((d : ℂ) ^ r)⁻¹ * ((Fintype.card α : ℂ)⁻¹
        * trace (siteHom α (Cfg d r) Fᴴ * ((G.Ug)ᴴ * siteHom α (Cfg d r) O * G.Ug))) := by
  rw [G.inner_Trow_emb, TcU, trace_mul_ptrA]

/-! ### Products and powers of rows (lem:row-basic (iv), lem:row-powers) -/

theorem Trow_pow_mem_Iic {c : ℤ} {x : Hs d} (hx : x ∈ HL (Set.Iic c)) :
    ∀ n : ℕ, (G.Trow ^ n) x ∈ HL (Set.Iic c)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact G.Trow_mem_Iic (Trow_pow_mem_Iic hx n)

/-- `E_I T^n O = (𝒯_I)^n E_I O` (lem:row-basic (iv), lem:row-powers in `ℋ` form). -/
theorem toMat_Trow_pow {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Iic (a + r - 1))) :
    ∀ n : ℕ, toMat a r ((G.Trow ^ n) x) = (G.TcU)^[n] (toMat a r x)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply, G.toMat_Trow (G.Trow_pow_mem_Iic hx n),
      toMat_Trow_pow hx n, Function.iterate_succ_apply']

theorem EL_Trow_pow {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Iic (a + r - 1))) (n : ℕ) :
    EL (Iv a r) ((G.Trow ^ n) x) = emb a r ((G.TcU)^[n] (toMat a r x)) := by
  rw [← emb_toMat, G.toMat_Trow_pow hx n]

/-- Two rows: `E_I T_G T_{G'} O = 𝒯_I^G 𝒯_I^{G'} E_I O`. -/
theorem EL_Trow_Trow {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (G' : Gate β d)
    {a : ℤ} {r : ℕ} {x : Hs d} (hx : x ∈ HL (Set.Iic (a + r - 1))) :
    EL (Iv a r) (G.Trow (G'.Trow x)) = emb a r (G.TcU (G'.TcU (toMat a r x))) := by
  rw [G.EL_Trow (G'.Trow_mem_Iic hx), G'.toMat_Trow hx]

/-- `⟨F, T^n O⟩ = ⟨F, 𝒯_I^n O⟩` for `F, O ∈ Alg_I` (lem:row-powers in `ℋ` form). -/
theorem inner_Trow_pow_emb {r : ℕ} (a : ℤ) (F O : Matrix (Cfg d r) (Cfg d r) ℂ) (n : ℕ) :
    ⟪emb a r F, (G.Trow ^ n) (emb a r O)⟫_ℂ
      = ((d : ℂ) ^ r)⁻¹ * trace (Fᴴ * (G.TcU)^[n] O) := by
  rw [inner_emb_left, G.toMat_Trow_pow (emb_mem_Iic a r O), toMat_emb, inner_emb]

/-! ### The fibre of the row -/

/-- **`T(k)`**, the fibre of the row at `k` (sec:rows, after lem:row-K). -/
def Tf (k : ℝ) : Kf d →L[ℂ] Kf d := fibOp G.Trow k

/-- `‖T(k)‖ ≤ 1` (fields `T_norm`, `Tu_norm`). -/
theorem norm_Tf_le (k : ℝ) : ‖G.Tf k‖ ≤ 1 := (norm_fibOp_le _ k).trans G.norm_Trow_le

theorem shComm_Trow : ShComm G.Trow := fun n v => G.Trow_Sh n v

theorem shComm_TrowA : ShComm G.TrowA := fun n v => G.TrowA_Sh n v

end Gate

end Kpz.Rows
