import Kpz.Rows.OneSite
import Kpz.Rows.SymGate

/-!
# Charge, current and the charge overlap of a row (sec:setting, lem:charge-current, lem:charge-row)

* `qv q x = q_x`, `jv q x = j_x` (eq:current), `ev q = e = q_0/√χ`, `xv q = 𝗑 = j_0/√χ`.
* lem:charge-current, the parts used later: the word structure of `q_x` (support exactly
  `{x}`) and of `j_x` (support exactly `{x, x+1}`, `jv_noOneSite`), `⟨q_x, q_y⟩ = χ δ`,
  `⟨q_x, j_y⟩ = 0`, `⟨j_x, j_y⟩ = 2χ δ`, `‖e‖ = 1`, `‖𝗑‖ = √2`.
* lem:charge-row: `bvec` (`b_n`), `bvec_mem` (`b_n ∈ ℋ_{(-∞,n]}`), `norm_bvec_le`
  (`‖b_n‖ ≤ √(γ_s χ)`), `inner_emb_bvec` (the defining formula), (i) `Trow_qv`,
  (ii) `inner_qv_bvec`, (iii) `inner_jv_bvec`.
* The closed forms used by the interface fields `window` and `overlap`:
  `inner_qv_Trow_qv` (`⟨q_0, T q_m⟩`) and `inner_xv_Trow_Sh_ev` (`⟨𝗑, T 𝖲^m e⟩ = ovj(m-1) - ovj m`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

variable {d s : ℕ} [NeZero d]

/-! ### Translates and padding -/

lemma shW_wd (n a : ℤ) {r : ℕ} (v : Fin r → Lt d) : shW n (wd a v) = wd (a + n) v := by
  refine Finsupp.ext fun x => ?_
  rw [shW_apply, wd_apply, wd_apply, wfun, wfun]
  by_cases h : a ≤ x - n ∧ x - n < a + r
  · rw [dif_pos h, dif_pos (by omega)]
    exact congrArg v (Fin.ext (by show (x - n - a).toNat = (x - (a + n)).toNat; congr 1; ring))
  · rw [dif_neg h, dif_neg (by omega)]

lemma Sh_emb (n a : ℤ) {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Sh n (emb a r Y) = emb (a + n) r Y := by
  unfold emb
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, Sh_ew, shW_wd]

lemma emb_zero (a : ℤ) (r : ℕ) : emb (d := d) a r 0 = 0 := by
  have := emb_smul (d := d) a (0 : ℂ) (0 : Matrix (Cfg d r) (Cfg d r) ℂ)
  rwa [zero_smul, zero_smul] at this

/-- If the partial trace over site `j` kills `Y`, the words of `emb a r Y` all contain `a + j`. -/
lemma emb_apply_of_ptr {a : ℤ} {r : ℕ} {Y : Matrix (Cfg d r) (Cfg d r) ℂ} {j : Fin r}
    (h : (siteMU j).ptr Y = 0) {w : Word d} (hw : a + j ∉ w.support) :
    (emb a r Y : Word d → ℂ) w = 0 := by
  have hs : SuppIn {x | x ≠ a + j} w := fun x hx h' => hw (h' ▸ hx)
  have e := emb_ptr a j Y
  rw [h, emb_zero] at e
  have := congrArg (fun v : Hs d => (v : Word d → ℂ) w) e
  simp only at this
  rw [EL, cproj_apply_pos _ hs] at this
  rw [← this]; rfl

lemma trace_fL_conj (b : Lt d) : trace ((fL b)ᴴ) = if b = 0 then (d : ℂ) else 0 := by
  have := trace_fL b 0; rwa [fL_zero, Matrix.mul_one] at this

/-- Coefficients of a one-site operator in the product basis. -/
lemma cf_loc {r : ℕ} (v : Fin r → Lt d) (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    cf v (loc j o) = if (∀ i, i ≠ j → v i = 0) then (d : ℂ)⁻¹ * trace ((fL (v j))ᴴ * o) else 0 := by
  unfold cf Fv
  rw [tpv_conjTranspose, ← tpv_update_one, tpv_mul, trace_tpv,
    ← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self,
    Finset.prod_congr rfl (fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.mul_one, trace_fL_conj]),
    Finset.prod_ite_zero]
  have hiff : (∀ i ∈ univ.erase j, v i = 0) ↔ (∀ i, i ≠ j → v i = 0) :=
    ⟨fun h i hi => h i (Finset.mem_erase.2 ⟨hi, mem_univ i⟩),
      fun h i hi => h i (Finset.ne_of_mem_erase hi)⟩
  by_cases h : ∀ i, i ≠ j → v i = 0
  · rw [if_pos (hiff.2 h), if_pos h, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have e : (d : ℂ) ^ r = d * d ^ (r - 1) := by
      rw [← pow_succ']; congr 1; have := j.2; omega
    rw [e]; field_simp
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero, mul_zero]

/-! ### Charge and current -/

variable (q : Matrix (Fin d) (Fin d) ℂ)

/-- The charge `q_x` at site `x` (sec:setting). -/
def qv (x : ℤ) : Hs d := emb x 1 (loc 0 q)

/-- The bond current `j_x = i(q_x - q_{x+1})P_{x,x+1}` (eq:current). -/
def jv (x : ℤ) : Hs d := emb x 2 (jcur q 0 1)

/-- `e = q_0/√χ`. -/
def ev : Hs d := (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • qv q 0

/-- `𝗑 = j_0/√χ`. -/
def xv : Hs d := emb 0 2 (xcur q 0 1)

variable {q}

lemma xv_eq : xv q = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • jv q 0 := by
  unfold xv jv xcur; rw [emb_smul]

lemma Sh_qv (n x : ℤ) : Sh n (qv q x) = qv q (x + n) := Sh_emb n x _

lemma Sh_jv (n x : ℤ) : Sh n (jv q x) = jv q (x + n) := Sh_emb n x _

lemma qv_mem (x : ℤ) : qv q x ∈ HL (Iv x 1) := emb_mem x _

lemma jv_mem (x : ℤ) : jv q x ∈ HL (Iv x 2) := emb_mem x _

/-- The `I`-coefficients of `q_n` for an interval `I = [a, a+r)` containing `n`. -/
lemma toMat_qv {a n : ℤ} {r : ℕ} (h1 : a ≤ n) (h2 : n < a + r) :
    toMat a r (qv q n) = loc ⟨(n - a).toNat, by omega⟩ q := by
  set j : Fin r := ⟨(n - a).toNat, by omega⟩
  have hj : a + (j : ℤ) = n := by show a + (((n - a).toNat : ℕ) : ℤ) = n; omega
  refine ext_cf fun v => ?_
  rw [cf_toMat, cf_loc]
  by_cases h : ∀ i, i ≠ j → v i = 0
  · rw [if_pos h]
    have hs : SuppIn (Iv n 1) (wd a v) := by
      intro x hx
      have hx' : wd a v x ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hx)
      by_cases hin : a ≤ x ∧ x < a + r
      · have e : wd a v x = v ⟨(x - a).toNat, by omega⟩ := by rw [wd_apply, wfun, dif_pos hin]
        rw [e] at hx'
        by_cases hxj : (⟨(x - a).toNat, by omega⟩ : Fin r) = j
        · have := congrArg Fin.val hxj
          simp only [j] at this
          simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
        · exact absurd (h _ hxj) hx'
      · exact absurd (wd_apply_out a v hin) hx'
    unfold qv
    rw [emb_apply_of _ hs, cf_loc, if_pos (fun i hi => absurd (Subsingleton.elim i 0) hi)]
    have e : rst n 1 (wd a v) 0 = v j := by
      show wd a v (n + (((0 : Fin 1) : ℕ) : ℤ)) = v j
      rw [Fin.val_zero, Nat.cast_zero, add_zero, ← hj, wd_apply_add]
    rw [e]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hij, hi⟩ := h
    unfold qv
    refine emb_apply_out _ _ fun hs => hi ?_
    have := apply_eq_zero_of_suppIn hs (x := a + i) (by
      simp only [Iv, Set.mem_setOf_eq]
      intro hh
      apply hij; ext; simp only [j]; omega)
    rwa [wd_apply_add] at this

/-! ### Word structure (lem:charge-current (iii)) -/

lemma qv_support {x : ℤ} (hq : trace q = 0) {w : Word d} (hw : (qv q x : Word d → ℂ) w ≠ 0) :
    w.support = {x} := by
  have h1 : SuppIn (Iv x 1) w := by
    by_contra h; exact hw (emb_apply_out _ _ h)
  have h2 : x ∈ w.support := by
    by_contra h
    refine hw (emb_apply_of_ptr (j := 0) ?_ (by simpa using h))
    rw [ptr_loc_self, hq, mul_zero, zero_smul]
  refine Finset.Subset.antisymm (fun y hy => ?_) (Finset.singleton_subset_iff.2 h2)
  have := h1 (Finset.mem_coe.2 hy)
  simp only [Iv, Set.mem_setOf_eq] at this
  rw [Finset.mem_singleton]; push_cast at this; omega

lemma jv_support {x : ℤ} {w : Word d} (hw : (jv q x : Word d → ℂ) w ≠ 0) :
    SuppIn (Iv x 2) w ∧ x ∈ w.support ∧ x + 1 ∈ w.support := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨by by_contra h; exact hw (emb_apply_out _ _ h), ?_, ?_⟩
  · by_contra h
    exact hw (emb_apply_of_ptr (j := 0) (ptr_jcur_left h01 q) (by simpa using h))
  · by_contra h
    exact hw (emb_apply_of_ptr (j := 1) (ptr_jcur_right h01 q) (by simpa using h))

/-- Every word of `j_x` has non-identity (traceless) letters at `x` and `x+1`
(lem:charge-current (iii)). -/
theorem jv_letters {x : ℤ} {w : Word d} (hw : (jv q x : Word d → ℂ) w ≠ 0) :
    w x ≠ 0 ∧ w (x + 1) ≠ 0 :=
  ⟨Finsupp.mem_support_iff.1 (jv_support hw).2.1, Finsupp.mem_support_iff.1 (jv_support hw).2.2⟩

/-- `j_x` has no one-site part (lem:charge-current (iii)). -/
theorem jv_noOneSite (x y : ℤ) : NoOneSite y (jv q x) := by
  intro a _
  by_contra h
  obtain ⟨_, h1, h2⟩ := jv_support h
  rw [Finsupp.support_single_ne_zero _ (by assumption)] at h1 h2
  rw [Finset.mem_singleton] at h1 h2; omega

/-- `j_x ∈ ℋ_{(-∞, x+1]}` and every word of `j_x` has a letter at `x + 1`; in particular
`j_x ⊥ ℋ_{(-∞,x]}`. -/
lemma inner_jv_eq_zero_of_mem {x : ℤ} {v : Hs d} (hv : v ∈ HL (Set.Iic x)) :
    ⟪jv q x, v⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases h : (jv q x : Word d → ℂ) w = 0
  · left; exact h
  · right
    refine hv w fun hs => ?_
    have := hs (Finset.mem_coe.2 (jv_support h).2.2)
    simp only [Set.mem_Iic] at this; omega

/-! ### Inner products (lem:charge-current (ii)) -/

lemma inner_qv_qv_self (hqH : qᴴ = q) (x : ℤ) : ⟪qv q x, qv q x⟫_ℂ = ((chi q : ℝ) : ℂ) := by
  unfold qv
  rw [inner_emb, conjTranspose_loc, hqH, loc_mul_loc, trace_loc]
  have him : (trace (q * q)).im = 0 := by have := trace_self_im q; rwa [hqH] at this
  have e : trace (q * q) = (((trace (q * q)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e]; unfold chi
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  push_cast; field_simp

theorem inner_qv_qv (hqH : qᴴ = q) (hq : trace q = 0) (x y : ℤ) :
    ⟪qv q x, qv q y⟫_ℂ = if x = y then ((chi q : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact inner_qv_qv_self hqH x
  · refine inner_eq_zero_of _ _ fun w => ?_
    by_contra hc; push_neg at hc
    have := (qv_support hq hc.1).symm.trans (qv_support hq hc.2)
    exact h (Finset.singleton_injective this)

theorem inner_qv_jv (hq : trace q = 0) (x y : ℤ) : ⟪qv q x, jv q y⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_contra hc; push_neg at hc
  have h1 := qv_support hq hc.1
  obtain ⟨_, h2, h3⟩ := jv_support hc.2
  rw [h1, Finset.mem_singleton] at h2 h3; omega

theorem inner_jv_qv (hq : trace q = 0) (x y : ℤ) : ⟪jv q x, qv q y⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_qv_jv hq, map_zero]

lemma inner_jv_jv_self (hqH : qᴴ = q) (hq : trace q = 0) (x : ℤ) :
    ⟪jv q x, jv q x⟫_ℂ = ((2 * chi q : ℝ) : ℂ) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  unfold jv
  rw [inner_emb]
  have h := hn_jcur_sq hqH hq h01
  rw [hn_sq] at h
  have him := trace_self_im (jcur q (0 : Fin 2) 1)
  have e : trace ((jcur q (0 : Fin 2) 1)ᴴ * jcur q 0 1)
      = (((trace ((jcur q (0 : Fin 2) 1)ᴴ * jcur q 0 1)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [e, h]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  push_cast; field_simp

theorem inner_jv_jv (hqH : qᴴ = q) (hq : trace q = 0) (x y : ℤ) :
    ⟪jv q x, jv q y⟫_ℂ = if x = y then ((2 * chi q : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact inner_jv_jv_self hqH hq x
  · refine inner_eq_zero_of _ _ fun w => ?_
    by_contra hc; push_neg at hc
    obtain ⟨hs1, h1, h2⟩ := jv_support hc.1
    obtain ⟨hs2, h3, h4⟩ := jv_support hc.2
    have e1 := hs1 (Finset.mem_coe.2 h3)
    have e2 := hs1 (Finset.mem_coe.2 h4)
    have e3 := hs2 (Finset.mem_coe.2 h1)
    simp only [Iv, Set.mem_setOf_eq] at e1 e2 e3
    push_cast at e1 e2 e3
    omega

theorem norm_xv (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : ‖xv q‖ = Real.sqrt 2 := by
  unfold xv; rw [norm_emb, nrmA_xcur hqH hq0 hq (by decide)]

theorem norm_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) : ‖ev q‖ = 1 := by
  have hchi := chi_pos hqH hq0
  have h1 : ‖qv q 0‖ = Real.sqrt (chi q) := by
    have h2 : ‖qv q 0‖ ^ 2 = chi q := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_qv_qv_self hqH 0]; simp
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  unfold ev
  rw [norm_smul, h1, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.2 hchi).ne']

/-! ### The vectors `b_n` (lem:charge-row) -/

lemma ext1_one {r : ℕ} : ext1 (fun _ : Fin r => (1 : Matrix (Fin d) (Fin d) ℂ)) = fun _ => 1 := by
  funext x; unfold ext1; split_ifs <;> rfl

variable (s) in
/-- `⟨f_{w'}, b_n⟩` computed on the interval `[n+1-k, n]`. -/
def bvk (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) (w' : Word d) (k : ℕ) : ℂ :=
  Kpz.Rows.Gate.tauA ((symGate s u).chn (fun _ => 1) (lout w') (n + 1 - k) k (QA s q))

lemma bvk_succ (u : ℝ) {n : ℤ} {w' : Word d} {k : ℕ} (hw : SuppIn (Set.Ici (n + 1 - k)) w') :
    bvk s u q n w' (k + 1) = bvk s u q n w' k := by
  unfold bvk
  have e : n + 1 - ((k + 1 : ℕ) : ℤ) = (n + 1 - k) - 1 := by push_cast; ring
  rw [e]
  exact (symGate _ u).tauA_chn_ext_left _ _ (n + 1 - k) k (QA s q) rfl
    (lout_of_eq_zero (apply_eq_zero_of_suppIn hw (by simp only [Set.mem_Ici]; omega)))

lemma bvk_add (u : ℝ) {n : ℤ} {w' : Word d} {k : ℕ} (hw : SuppIn (Set.Ici (n + 1 - k)) w') :
    ∀ m : ℕ, bvk s u q n w' (k + m) = bvk s u q n w' k
  | 0 => rfl
  | m + 1 => by
    have hs : SuppIn (Set.Ici (n + 1 - ((k + m : ℕ) : ℤ))) w' :=
      hw.mono fun x hx => by simp only [Set.mem_Ici] at hx ⊢; push_cast; omega
    rw [← add_assoc, bvk_succ u hs, bvk_add u hw m]

open Classical in
variable (s) in
/-- The coefficient `⟨f_{w'}, b_n⟩` (lem:charge-row): `(τ_A ⊗ τ)(f_{w'}^* U_{[m,n]}^*(Q_A ⊗ 1)U_{[m,n]})`
for `m` left of the support of `w'`, and `0` if `w'` has a letter right of `n`. -/
def bco (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) (w' : Word d) : ℂ :=
  if SuppIn (Set.Iic n) w' then bvk s u q n w' (Setting.bd w' + n.natAbs + 1) else 0

/-- Independence of the left end `m` (lem:charge-row, "well defined"). -/
lemma bco_eq (u : ℝ) {n : ℤ} {w' : Word d} {k : ℕ} (hn : SuppIn (Set.Iic n) w')
    (hk : SuppIn (Set.Ici (n + 1 - k)) w') : bco s u q n w' = bvk s u q n w' k := by
  have hK : SuppIn (Set.Ici (n + 1 - ((Setting.bd w' + n.natAbs + 1 : ℕ) : ℤ))) w' := by
    intro x hx
    have := natAbs_le_bd (Finset.mem_coe.1 hx)
    simp only [Set.mem_Ici]; omega
  unfold bco; rw [if_pos hn]
  rcases le_total k (Setting.bd w' + n.natAbs + 1) with h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h; rw [hm, bvk_add u hk m]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h; rw [hm, bvk_add u hK m]

lemma bvk_eq_cf (u : ℝ) {n a : ℤ} {r : ℕ} {w' : Word d} (hw : SuppIn (Iv a r) w')
    (hc : a + r - 1 = n) :
    bvk s u q n w' r = cf (rst a r w') ((symGate s u).Tb (QA s q) 1) := by
  rw [← tpv_one, Kpz.Rows.Gate.cf_Tb, ext1_one]
  unfold bvk
  have e : n + 1 - (r : ℤ) = a := by omega
  rw [e]
  have h := (symGate s u).chn_shift (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ))
    (ext1 fun j : Fin r => (fL (rst a r w' j))ᴴ) a r 0 (QA s q)
  rw [zero_add] at h
  rw [lout_eq_ext1 hw, ← h]

/-- `⟨f_{w'}, b_n⟩` for `w'` in an interval `[a, c]`, `c ≤ n`: the gates right of `c` contribute
`λ^{n-c}` (lem:onesite(ii)). -/
lemma bco_eq_cf (u : ℝ) (hq : trace q = 0) {n a : ℤ} {r : ℕ} {w' : Word d}
    (hw : SuppIn (Iv a r) w') (hc : a + r - 1 ≤ n) :
    bco s u q n w' = (1 - ((Kpz.Wu s u : ℝ) : ℂ)⁻¹) ^ (n - (a + r - 1)).toNat
      * cf (rst a r w') ((symGate s u).Tb (QA s q) 1) := by
  set m := (n - (a + r - 1)).toNat
  have hm : n - (a + r - 1) = m := by omega
  have hn : SuppIn (Set.Iic n) w' := hw.mono fun x hx => by
    simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; omega
  have hk : SuppIn (Set.Ici (n + 1 - ((r + m : ℕ) : ℤ))) w' := hw.mono fun x hx => by
    simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; push_cast; omega
  rw [bco_eq u hn hk, ← bvk_eq_cf u hw (rfl : a + r - 1 = a + r - 1)]
  unfold bvk
  have e1 : n + 1 - ((r + m : ℕ) : ℤ) = a := by push_cast; omega
  have e2 : a + r - 1 + 1 - (r : ℤ) = a := by ring
  rw [e1, e2, Kpz.Rows.Gate.chn_append, chn_QA u q hq (a + r) m (fun _ _ => rfl) (fun j _ => lout_of_eq_zero
    (apply_eq_zero_of_suppIn hw (by simp only [Iv, Set.mem_setOf_eq]; omega))), Kpz.Rows.Gate.chn_smul, Kpz.Rows.Gate.tauA_smul]

/-- The coefficient bound: `∑_{w ∈ W} |⟨f_w, b_n⟩|² ≤ ‖Q_A‖_A²`. -/
lemma sum_bco_le (u : ℝ) (n : ℤ) (W : Finset (Word d)) :
    ∑ w ∈ W, ‖bco s u q n w‖ ^ 2 ≤ (hn (QA s q) / Real.sqrt (Fintype.card (SymIdx d s))) ^ 2 := by
  set N : ℕ := W.sup Setting.bd + n.natAbs + 1
  set a : ℤ := n + 1 - N
  have hc : a + (N : ℤ) - 1 = n := by ring
  have hcov : ∀ w ∈ W, SuppIn (Set.Iic n) w → SuppIn (Iv a N) w := fun w hw hn x hx => by
    have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
    have h2 : Setting.bd w ≤ W.sup Setting.bd := Finset.le_sup hw
    have h3 := hn hx
    simp only [Set.mem_Iic] at h3
    simp only [Iv, Set.mem_setOf_eq, a, N]; omega
  calc ∑ w ∈ W, ‖bco s u q n w‖ ^ 2
      ≤ ∑ w ∈ W, ‖(emb a N ((symGate s u).Tb (QA s q) 1) : Word d → ℂ) w‖ ^ 2 := by
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hn : SuppIn (Set.Iic n) w
        · have hI := hcov w hw hn
          rw [bco_eq (k := N) u hn (hI.mono fun x hx => by
              simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; omega),
            bvk_eq_cf u hI hc, emb_apply_of _ hI]
        · unfold bco; rw [if_neg hn, norm_zero, zero_pow two_ne_zero]; positivity
    _ ≤ ‖emb a N ((symGate s u).Tb (QA s q) 1)‖ ^ 2 := sum_le_norm_sq _ _
    _ = nrmA ((symGate s u).Tb (QA s q) (1 : Matrix (Cfg d N) (Cfg d N) ℂ)) ^ 2 := by rw [norm_emb]
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((symGate _ u).nrmA_Tb_one_le _) 2

variable (s) in
/-- The vector `b_n ∈ ℋ` of lem:charge-row. -/
def bvec (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (n : ℤ) : Hs d :=
  ⟨bco s u q n, memℓp2 _ _ (sum_bco_le u n)⟩

lemma bvec_apply (u : ℝ) (n : ℤ) (w : Word d) : (bvec s u q n : Word d → ℂ) w = bco s u q n w := rfl

/-- `b_n ∈ ℋ_{(-∞,n]}`. -/
theorem bvec_mem (u : ℝ) (n : ℤ) : bvec s u q n ∈ HL (Set.Iic n) := fun w hw => by
  rw [bvec_apply]; unfold bco; rw [if_neg hw]

theorem norm_bvec_le' (u : ℝ) (n : ℤ) :
    ‖bvec s u q n‖ ≤ hn (QA s q) / Real.sqrt (Fintype.card (SymIdx d s)) :=
  norm_le_of_sums _ (div_nonneg (hn_nonneg _) (Real.sqrt_nonneg _)) (sum_bco_le u n)

/-- `‖b_n‖ ≤ √(γ_s χ)` (lem:charge-row). -/
theorem norm_bvec_le (hd : 2 ≤ d) (hqH : qᴴ = q) (hq : trace q = 0) (u : ℝ) (n : ℤ) :
    ‖bvec s u q n‖ ≤ Real.sqrt (gam d s * chi q) := by
  refine (norm_bvec_le' u n).trans (le_of_eq ?_)
  have hA : (0 : ℝ) < Fintype.card (SymIdx d s) := Nat.cast_pos.2 Fintype.card_pos
  have h := tauA_QA_sq (s := s) hd hqH hq
  unfold Kpz.Rows.Gate.tauA at h
  have htr : trace (QA s q * QA s q)
      = (Fintype.card (SymIdx d s) : ℂ) * ((gam d s * chi q : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
  have hsq : hn (QA s q) ^ 2 = (Fintype.card (SymIdx d s) : ℝ) * (gam d s * chi q) := by
    rw [hn_sq, QA_conjTranspose, hqH, htr]; simp
  rw [div_eq_iff (Real.sqrt_ne_zero'.2 hA), ← Real.sqrt_sq (hn_nonneg _), hsq,
    Real.sqrt_mul hA.le]
  ring

/-- `I`-coefficients of `b_n` for `I = [a, c]`, `c ≤ n`. -/
theorem toMat_bvec (u : ℝ) (hq : trace q = 0) {n a : ℤ} {r : ℕ} (hc : a + r - 1 ≤ n) :
    toMat a r (bvec s u q n)
      = (1 - ((Kpz.Wu s u : ℝ) : ℂ)⁻¹) ^ (n - (a + r - 1)).toNat • (symGate s u).Tb (QA s q) 1 := by
  refine ext_cf fun v => ?_
  rw [cf_toMat, bvec_apply, bco_eq_cf u hq (wd_supp a v) hc, rst_wd, cf_smul]

/-- **The defining formula of `b_n`** (lem:charge-row): for `F ∈ Alg_{[a,n]}`,
`⟨F, b_n⟩ = (τ_A ⊗ τ)(F^* U_{[a,n]}^*(Q_A ⊗ 1) U_{[a,n]})`. -/
theorem inner_emb_bvec (u : ℝ) (hq : trace q = 0) {n a : ℤ} {r : ℕ} (hc : a + r - 1 = n)
    (F : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r F, bvec s u q n⟫_ℂ = ((d : ℂ) ^ r)⁻¹ * trace (Fᴴ * (symGate s u).Tb (QA s q) 1) := by
  rw [inner_emb_left, toMat_bvec u hq hc.le, show (n - (a + r - 1)).toNat = 0 by omega, pow_zero,
    one_smul, inner_emb]

/-! ### lem:charge-row (i) -/

lemma Iv_one_subset (n a : ℤ) (r : ℕ) (h1 : a ≤ n) (h2 : n < a + r) : Iv n 1 ⊆ Iv a r := by
  intro x hx; simp only [Iv, Set.mem_setOf_eq] at hx ⊢; omega

/-- The coefficient of `T q_n` on a word `w'` inside `[n-K, n]`, after processing site `n`. -/
lemma Trow_qv_coef (u : ℝ) (n : ℤ) {w' : Word d} (K : ℕ) (hw : SuppIn (Iv (n - K) (K + 1)) w') :
    ((symGate s u).Trow (qv q n) : Word d → ℂ) w'
      = Kpz.Rows.Gate.tauA ((symGate s u).chn (fun _ => 1) (lout w') (n - K) K ((symGate s u).Phi 1 q (lout w' n))) := by
  have hx : qv q n ∈ HL (Set.Iic (n - K + ((K + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono ((Iv_subset_Iic n 1).trans (Set.Iic_subset_Iic.2 (by push_cast; omega))) (qv_mem n)
  have h1 : n - (K : ℤ) ≤ n := by omega
  have h2 : n < n - (K : ℤ) + ((K + 1 : ℕ) : ℤ) := by push_cast; omega
  calc ((symGate s u).Trow (qv q n) : Word d → ℂ) w'
      = (EL (Iv (n - K) (K + 1)) ((symGate s u).Trow (qv q n)) : Word d → ℂ) w' := by
        rw [EL, cproj_apply_pos _ hw]
    _ = _ := by
        rw [(symGate _ u).EL_Trow hx, emb_apply_of _ hw, toMat_qv h1 h2, Kpz.Rows.Gate.TcU_eq_Tb, ← tpv_update_one, Kpz.Rows.Gate.cf_Tb,
          lout_eq_ext1 hw, ← (symGate _ u).chn_shift _ _ (n - K) (K + 1) 0 1, zero_add]
        refine congrArg (Kpz.Rows.Gate.tauA) ?_
        rw [Kpz.Rows.Gate.chn]
        refine ((symGate _ u).chn_congr (Ai' := fun _ => 1) (n - K) K _ (fun j hj => ?_)
          (fun _ _ => rfl)).trans ?_
        · show ext1 _ (n - K + j - (n - K)) = 1
          rw [show n - (K : ℤ) + j - (n - K) = (0 : ℤ) + (j : ℕ) by ring,
            ext1_nat _ j (by omega), Function.update_apply, if_neg]
          intro h; rw [Fin.ext_iff] at h; simp only at h; omega
        · dsimp only
          rw [show n - (K : ℤ) + K - (n - K) = (0 : ℤ) + (K : ℕ) by ring]
          conv_rhs => rw [show n - (n - (K : ℤ)) = (0 : ℤ) + (K : ℕ) by ring]
          rw [ext1_nat _ K (by omega),
            ext1_nat _ K (by omega), Function.update_apply, if_pos (Fin.ext (by simp only; omega))]

/-- **lem:charge-row (i)**: `T q_n = q_n + b_{n-1} - b_n`. -/
theorem Trow_qv (u : ℝ) (n : ℤ) :
    (symGate s u).Trow (qv q n) = qv q n + bvec s u q (n - 1) - bvec s u q n := by
  refine ext_coef fun w' => ?_
  rw [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, bvec_apply, bvec_apply]
  have hqI : qv q n ∈ HL (Set.Iic n) :=
    HL_mono ((Iv_subset_Iic n 1).trans (Set.Iic_subset_Iic.2 (by push_cast; omega))) (qv_mem n)
  by_cases hn : SuppIn (Set.Iic n) w'
  · obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = Setting.bd w' + n.natAbs + 1 := ⟨_, rfl⟩
    have hw : SuppIn (Iv (n - K) (K + 1)) w' := fun x hx => by
      have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
      have h2 := hn hx
      simp only [Set.mem_Iic] at h2
      simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
    have hdi : (d : ℂ)⁻¹ * (d : ℂ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d))
    rw [Trow_qv_coef u n K hw, Phi1_one_q, Kpz.Rows.Gate.chn_sub, Kpz.Rows.Gate.chn_add, Kpz.Rows.Gate.chn_smul, Kpz.Rows.Gate.chn_smul, Kpz.Rows.Gate.tauA_sub,
      Kpz.Rows.Gate.tauA_add, Kpz.Rows.Gate.tauA_smul, Kpz.Rows.Gate.tauA_smul]
    -- the term `- U^* Q_A U`
    have h3 : Kpz.Rows.Gate.tauA ((symGate s u).chn (fun _ => 1) (lout w') (n - K) K ((symGate s u).Phi (QA s q) 1 (lout w' n)))
        = bco s u q n w' := by
      rw [bco_eq (k := K + 1) u hn (hw.mono fun x hx => by
        simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; push_cast; omega)]
      unfold bvk
      rw [show n + 1 - ((K + 1 : ℕ) : ℤ) = n - K by push_cast; ring, Kpz.Rows.Gate.chn,
        show n - (K : ℤ) + K = n by ring]
    -- the term `U_{[m,n-1]}^* Q_A U_{[m,n-1]}`
    have h2 : (d : ℂ)⁻¹ * trace (lout w' n) * Kpz.Rows.Gate.tauA ((symGate s u).chn (fun _ => 1) (lout w') (n - K) K (QA s q))
        = bco s u q (n - 1) w' := by
      rw [lout, trace_fL_conj]
      split_ifs with h0
      · have hn' : SuppIn (Set.Iic (n - 1)) w' := fun x hx => by
          have := hn hx
          simp only [Set.mem_Iic] at this ⊢
          rcases this.lt_or_eq with h | h
          · omega
          · subst h; exact absurd h0 (Finsupp.mem_support_iff.1 hx)
        rw [bco_eq (k := K) u hn' (hw.mono fun x hx => by
          simp only [Iv, Set.mem_setOf_eq, Set.mem_Ici] at hx ⊢; omega), hdi, one_mul]
        unfold bvk
        rw [show n - 1 + 1 - (K : ℤ) = n - K by ring]
      · have hn' : ¬ SuppIn (Set.Iic (n - 1)) w' := fun h => by
          have := h (Finsupp.mem_support_iff.2 h0)
          simp only [Set.mem_Iic] at this; omega
        unfold bco; rw [if_neg hn', mul_zero, zero_mul]
    -- the term `q_n`
    have h1 : (d : ℂ)⁻¹ * trace (lout w' n * q) * Kpz.Rows.Gate.tauA ((symGate s u).chn (fun _ => 1) (lout w') (n - K) K 1)
        = (qv q n : Word d → ℂ) w' := by
      have hI : qv q n ∈ HL (Iv (n - K) (K + 1)) :=
        HL_mono (Iv_one_subset n _ _ (by omega) (by push_cast; omega)) (qv_mem n)
      rw [(symGate _ u).chn_one_one (n - K) K (fun _ _ => rfl), Kpz.Rows.Gate.tauA_smul, Kpz.Rows.Gate.tauA_one, mul_one,
        ← emb_eq_of_mem hI, emb_apply_of _ hw, toMat_qv (by omega) (by push_cast; omega), cf_loc]
      have hf : ∀ j ∈ Finset.range K, (d : ℂ)⁻¹ * trace (lout w' (n - K + j))
          = if w' (n - K + j) = 0 then 1 else 0 := fun j _ => by
        rw [lout, trace_fL_conj]; split_ifs
        · exact hdi
        · exact mul_zero _
      rw [Finset.prod_congr rfl hf, Finset.prod_ite_zero, Finset.prod_const_one]
      have hj : rst (n - K) (K + 1) w' ⟨(n - (n - K)).toNat, by omega⟩ = w' n := by
        show w' (n - K + (((n - (n - K)).toNat : ℕ) : ℤ)) = w' n
        congr 1; omega
      have hiff : (∀ j ∈ Finset.range K, w' (n - K + j) = 0) ↔
          (∀ i : Fin (K + 1), i ≠ ⟨(n - (n - K)).toNat, by omega⟩ →
            rst (n - K) (K + 1) w' i = 0) := by
        constructor
        · intro h i hi
          have : (i : ℕ) < K := by
            have := i.isLt
            rcases Nat.lt_succ_iff_lt_or_eq.1 this with h' | h'
            · exact h'
            · exact absurd (Fin.ext (by simp only; omega)) hi
          exact h i (Finset.mem_range.2 this)
        · intro h j hj
          exact h ⟨j, by have := Finset.mem_range.1 hj; omega⟩
            (fun e => by rw [Fin.ext_iff] at e; simp only at e; have := Finset.mem_range.1 hj; omega)
      rw [hj]
      by_cases hP : ∀ j ∈ Finset.range K, w' (n - K + j) = 0
      · rw [if_pos hP, if_pos (hiff.1 hP), mul_one]; rfl
      · rw [if_neg hP, if_neg (fun h => hP (hiff.2 h)), mul_zero]
    rw [h1, h2, h3]
  · have e0 : ((symGate s u).Trow (qv q n) : Word d → ℂ) w' = 0 := (symGate _ u).Trow_mem_Iic hqI w' hn
    have e1 : (qv q n : Word d → ℂ) w' = 0 := hqI w' hn
    have e2 : bco s u q (n - 1) w' = 0 := bvec_mem u (n - 1) w'
      (fun h => hn (h.mono (Set.Iic_subset_Iic.2 (by omega))))
    have e3 : bco s u q n w' = 0 := bvec_mem u n w' hn
    rw [e0, e1, e2, e3]; ring

/-! ### lem:charge-row (ii), (iii) and the overlap identities -/

/-- `⟨q_0, b_n⟩/χ` (lem:charge-row (ii)): `(γ_s/W) λ^n` for `n ≥ 0`, `0` for `n < 0`, `λ = 1-1/W`. -/
def ovq (d s : ℕ) (u : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ n then ((gam d s / Kpz.Wu s u * (1 - 1 / Kpz.Wu s u) ^ n.toNat : ℝ) : ℂ) else 0

/-- **lem:charge-row (ii)**: `⟨q_0, b_n⟩ = λ^n χ γ_s/W` for `n ≥ 0` and `0` for `n < 0`. -/
theorem inner_qv_bvec (hd : 2 ≤ d) (hqH : qᴴ = q) (hq : trace q = 0) (u : ℝ) (n : ℤ) :
    ⟪qv q 0, bvec s u q n⟫_ℂ = ((chi q : ℝ) : ℂ) * ovq d s u n := by
  unfold ovq
  split_ifs with hn
  · have hc : (0 : ℤ) + ((1 : ℕ) : ℤ) - 1 ≤ n := by omega
    unfold qv
    rw [inner_emb_left, toMat_bvec u hq hc, inner_emb, Matrix.mul_smul, trace_smul, smul_eq_mul,
      mul_left_comm, trace_loc_Tb hd hqH hq u,
      show n - ((0 : ℤ) + ((1 : ℕ) : ℤ) - 1) = n by push_cast; ring]
    push_cast; ring
  · rw [mul_zero]
    refine inner_eq_zero_of _ _ fun w => ?_
    by_cases h : (qv q 0 : Word d → ℂ) w = 0
    · left; exact h
    · right
      have hs := qv_support hq h
      refine bvec_mem u n w fun h' => ?_
      have := h' (show (0 : ℤ) ∈ (w.support : Set ℤ) by rw [hs]; simp)
      simp only [Set.mem_Iic] at this; omega

/-- **lem:charge-row (iii)**: `⟨j_0, b_n⟩ = g λ^{n-1}` for `n ≥ 1` and `0` for `n ≤ 0`,
`g = 2uχγ_s/W²`; i.e. `⟨j_0, b_n⟩ = χ · ovj n`. -/
theorem inner_jv_bvec (hd : 2 ≤ d) (hqH : qᴴ = q) (hq : trace q = 0) (u : ℝ) (n : ℤ) :
    ⟪jv q 0, bvec s u q n⟫_ℂ = ((chi q : ℝ) : ℂ) * Kpz.ovj d s u n := by
  unfold Kpz.ovj
  split_ifs with hn
  · have hc : (0 : ℤ) + ((2 : ℕ) : ℤ) - 1 ≤ n := by omega
    unfold jv
    rw [inner_emb_left, toMat_bvec u hq hc, inner_emb, Matrix.mul_smul, trace_smul, smul_eq_mul,
      mul_left_comm, trace_jcur_Tb hd hqH hq u,
      show n - ((0 : ℤ) + ((2 : ℕ) : ℤ) - 1) = n - 1 by push_cast; ring]
    push_cast; ring
  · rw [mul_zero]
    exact inner_jv_eq_zero_of_mem (HL_mono (Set.Iic_subset_Iic.2 (by omega)) (bvec_mem u n))

/-- `⟨q_0, T q_m⟩ = χ (δ_{m0} + ovq(m-1) - ovq(m))` (lem:charge-row (i),(ii)). -/
theorem inner_qv_Trow_qv (hd : 2 ≤ d) (hqH : qᴴ = q) (hq : trace q = 0) (u : ℝ) (m : ℤ) :
    ⟪qv q 0, (symGate s u).Trow (qv q m)⟫_ℂ
      = ((chi q : ℝ) : ℂ) * ((if m = 0 then 1 else 0) + ovq d s u (m - 1) - ovq d s u m) := by
  rw [Trow_qv, inner_sub_right, inner_add_right, inner_qv_qv hqH hq, inner_qv_bvec hd hqH hq,
    inner_qv_bvec hd hqH hq]
  rcases eq_or_ne m 0 with h | h
  · subst h; rw [if_pos rfl, if_pos rfl]; ring
  · rw [if_neg (Ne.symm h), if_neg h]; ring

lemma conj_inv_sqrt (x : ℝ) : (starRingEnd ℂ) (((Real.sqrt x : ℝ) : ℂ))⁻¹ = ((Real.sqrt x : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

lemma inv_sqrt_mul_inv_sqrt_mul {x : ℝ} (hx : 0 < x) (y : ℂ) :
    ((Real.sqrt x : ℝ) : ℂ)⁻¹ * (((Real.sqrt x : ℝ) : ℂ)⁻¹ * ((x : ℂ) * y)) = y := by
  have hc : ((x : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx.le]
  have hc0 : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hx)
  rw [hc]; field_simp

/-- `⟨e, T 𝖲^m e⟩ = δ_{m0} + ovq(m-1) - ovq(m)`: the coefficients of the series
`⟨e_k, T(k) e_k⟩ = χ^{-1} Σ_m z^m ⟨q_0, T q_m⟩` in the proof of prop:window. -/
theorem inner_ev_Trow_Sh_ev (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (u : ℝ) (m : ℤ) :
    ⟪ev q, (symGate s u).Trow (Sh m (ev q))⟫_ℂ = (if m = 0 then 1 else 0) + ovq d s u (m - 1) - ovq d s u m := by
  unfold ev
  rw [map_smul, Sh_qv, zero_add, map_smul, inner_smul_left, inner_smul_right,
    inner_qv_Trow_qv hd hqH hq, conj_inv_sqrt, inv_sqrt_mul_inv_sqrt_mul (chi_pos hqH hq0)]

/-- `⟨𝗑, T 𝖲^m e⟩ = ovj(m-1) - ovj(m)`: the summands of the field `overlap`
(proof of thm:floor), from lem:charge-row (i),(iii) and `⟨j_0, q_m⟩ = 0`. -/
theorem inner_xv_Trow_Sh_ev (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (u : ℝ) (m : ℤ) :
    ⟪xv q, (symGate s u).Trow (Sh m (ev q))⟫_ℂ = Kpz.ovj d s u (m - 1) - Kpz.ovj d s u m := by
  rw [xv_eq]
  unfold ev
  rw [map_smul, Sh_qv, zero_add, map_smul, Trow_qv, inner_smul_left, inner_smul_right,
    inner_sub_right, inner_add_right, inner_jv_qv hq, inner_jv_bvec hd hqH hq,
    inner_jv_bvec hd hqH hq, zero_add, ← mul_sub, conj_inv_sqrt,
    inv_sqrt_mul_inv_sqrt_mul (chi_pos hqH hq0)]

end Kpz.Rows
