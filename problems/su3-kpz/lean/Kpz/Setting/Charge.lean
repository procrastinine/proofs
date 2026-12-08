import Kpz.Setting.Tail
import Kpz.Setting.SwapCharge

/-!
# Charge, current and the continuity equation for a general bond

lem:lf-current and lem:charge-current for the chain with site `ℂ^d`
and a Hermitian bond `η : Bond d` that conserves the one-site charge `q`,
`[h, q ⊗ 1 + 1 ⊗ q] = 0` (`Bond.Conserves`; for a Lax family this is the invariance of `h`,
sec:groups-axioms). The charge `q_x = Kpz.Rows.qv q x`, `e = Kpz.Rows.ev q` and `χ = Kpz.CurrentBound.chi q` do
not depend on the bond and are reused.

* `jcur2 η q = i[h, 1 ⊗ q]`, the two-site current density of lem:lf-current, and
  `η.jv q x = j_x` (sites `x, x+1`), `η.xv q = 𝗑 = j_0/√χ`.
* `ptr_jcur2_left`, `ptr_jcur2_right`: both one-site partial traces of `j` vanish (the first
  from charge conservation), so every word of `j_x` has non-identity letters at `x` and `x+1`
  (`jv_support`); hence `⟨q_x, j_y⟩ = 0` and `⟨j_x, j_y⟩ = δ_{xy} ‖j_0‖²` (`inner_jv_jv`).
* `ι = ‖j_0‖²/χ` (`iota`), `norm_xv_sq`: `‖𝗑‖² = ι`.
* `Kfun_qv`: **lem:charge-current (i)**, `K q_x = i (j_x - j_{x-1})`, and the continuity equation
  `hasDerivAt_U_qv`: `d/dt U_t q_x = U_t (j_{x-1} - j_x)`.
* `ct η q t x = Re ⟨q_x, U_t q_0⟩/χ` (lem:symmetries) with `ct_summable` and `ct_sum`
  (`Σ_x c_t(x) = 1`, from the continuity equation).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### Cyclicity of the partial trace over a site -/

/-- The partial trace over a tensor factor is cyclic for the operators of that factor. -/
lemma ptr_mul_E_comm {A : Type*} [Ring A] [Algebra ℂ A] {n : Type*} [Fintype n] [DecidableEq n]
    (U : MU A n) (x : A) (c e : n) : U.ptr (x * U.E c e) = U.ptr (U.E c e * x) := by
  unfold MU.ptr
  congr 1
  have h1 : ∀ a b, U.E a b * (x * U.E c e) * U.E b a
      = if e = b then U.E a e * x * U.E c a else 0 := by
    intro a b
    rw [mul_assoc, mul_assoc, U.mul_E c e b a]
    split_ifs with h
    · subst h; rw [← mul_assoc]
    · simp
  have h2 : ∀ a b, U.E a b * (U.E c e * x) * U.E b a
      = if b = c then U.E a e * x * U.E c a else 0 := by
    intro a b
    rw [← mul_assoc, U.mul_E a b c e]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1, h2, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp

lemma ptr_mul_loc_comm {r : ℕ} (j : Fin r) (x : Matrix (Cfg d r) (Cfg d r) ℂ)
    (o : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU j).ptr (x * loc j o) = (siteMU j).ptr (loc j o * x) := by
  rw [loc_eq_sum, Finset.mul_sum, Finset.sum_mul, (siteMU j).ptr_sum, (siteMU j).ptr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, (siteMU j).ptr_sum, (siteMU j).ptr_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (siteMU j).ptr_smul, (siteMU j).ptr_smul, ptr_mul_E_comm]

/-! ### The current -/

namespace Bond

variable (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ)

/-- The bond conserves the charge `q`: `[h, q ⊗ 1 + 1 ⊗ q] = 0`. -/
def Conserves : Prop := η.h * (loc 0 q + loc 1 q) = (loc 0 q + loc 1 q) * η.h

/-- The current density `j = i[h, 1 ⊗ q]` on two sites (lem:lf-current). -/
def jcur2 : Matrix (Cfg d 2) (Cfg d 2) ℂ := Complex.I • (η.h * loc 1 q - loc 1 q * η.h)

/-- The bond current `j_x` on the sites `x, x+1`. -/
def jv (x : ℤ) : Hs d := emb x 2 (η.jcur2 q)

/-- `𝗑 = j_0/√χ`. -/
def xv : Hs d := (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jv q 0

/-- `‖j_0‖² = τ(j²)`. -/
def jsq : ℝ := ‖η.jv q 0‖ ^ 2

/-- `ι = ‖j_0‖²/χ = τ(j²)/χ` (lem:lf-current). -/
def iota : ℝ := η.jsq q / chi q

variable {η q}

lemma jcur2_conjTranspose (hqH : qᴴ = q) : (η.jcur2 q)ᴴ = η.jcur2 q := by
  unfold jcur2
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_loc, hqH, η.herm, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]

/-- The partial trace of `j` over the right site vanishes. -/
lemma ptr_jcur2_right : (siteMU (1 : Fin 2)).ptr (η.jcur2 q) = 0 := by
  unfold jcur2
  rw [(siteMU (1 : Fin 2)).ptr_smul, (siteMU (1 : Fin 2)).ptr_sub, ptr_mul_loc_comm, sub_self,
    smul_zero]

/-- With charge conservation, the partial trace of `j` over the left site vanishes. -/
lemma ptr_jcur2_left (hc : η.Conserves q) : (siteMU (0 : Fin 2)).ptr (η.jcur2 q) = 0 := by
  have e : η.h * loc 1 q - loc 1 q * η.h = -(η.h * loc 0 q - loc 0 q * η.h) := by
    have := hc; unfold Conserves at this
    rw [Matrix.mul_add, Matrix.add_mul] at this
    rw [neg_sub]
    have h2 : η.h * loc 1 q - loc 1 q * η.h = loc 0 q * η.h - η.h * loc 0 q := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (η.h * loc 1 q), this, add_comm]
    exact h2
  unfold jcur2
  rw [e, (siteMU (0 : Fin 2)).ptr_smul, (siteMU (0 : Fin 2)).ptr_neg,
    (siteMU (0 : Fin 2)).ptr_sub, ptr_mul_loc_comm, sub_self, neg_zero, smul_zero]

lemma Sh_jv (n x : ℤ) : Sh n (η.jv q x) = η.jv q (x + n) := Sh_emb n x _

lemma jv_mem (x : ℤ) : η.jv q x ∈ HL (Iv x 2) := emb_mem x _

lemma jv_mem_Loc (x : ℤ) : η.jv q x ∈ Loc d := mem_Loc_of_mem (jv_mem x)

lemma xv_mem : η.xv q ∈ HL (Iv 0 2) := Submodule.smul_mem _ _ (jv_mem 0)

/-- Every word of `j_x` lies in `[x, x+1]` and has non-identity letters at both sites
(lem:charge-current (iii)). -/
lemma jv_support (hc : η.Conserves q) {x : ℤ} {w : Word d} (hw : (η.jv q x : Word d → ℂ) w ≠ 0) :
    SuppIn (Iv x 2) w ∧ x ∈ w.support ∧ x + 1 ∈ w.support := by
  refine ⟨by by_contra h; exact hw (emb_apply_out _ _ h), ?_, ?_⟩
  · by_contra h
    exact hw (emb_apply_of_ptr (j := 0) (ptr_jcur2_left hc) (by simpa using h))
  · by_contra h
    exact hw (emb_apply_of_ptr (j := 1) ptr_jcur2_right (by simpa using h))

lemma jv_mem_H0 (hc : η.Conserves q) (x : ℤ) : η.jv q x ∈ H0 := by
  rw [mem_H0]; by_contra h
  have := (jv_support hc h).2.1
  simp at this

/-- `j_x` has no one-site part (lem:charge-current (iii)). -/
theorem jv_noOneSite (hc : η.Conserves q) (x y : ℤ) : NoOneSite y (η.jv q x) := by
  intro a ha
  by_contra h
  obtain ⟨_, h1, h2⟩ := jv_support hc h
  rw [Finsupp.support_single_ne_zero _ ha] at h1 h2
  rw [Finset.mem_singleton] at h1 h2; omega

theorem inner_qv_jv (hc : η.Conserves q) (hq : trace q = 0) (x y : ℤ) :
    ⟪qv q x, η.jv q y⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_contra hcon; push_neg at hcon
  have h1 := qv_support hq hcon.1
  obtain ⟨_, h2, h3⟩ := jv_support hc hcon.2
  rw [h1, Finset.mem_singleton] at h2 h3; omega

lemma norm_jv (x : ℤ) : ‖η.jv q x‖ = ‖η.jv q 0‖ := by
  have := Sh_jv (η := η) (q := q) x 0
  rw [zero_add] at this
  rw [← this, LinearIsometryEquiv.norm_map]

/-- `⟨j_x, j_y⟩ = δ_{xy} ‖j_0‖²`. -/
theorem inner_jv_jv (hc : η.Conserves q) (x y : ℤ) :
    ⟪η.jv q x, η.jv q y⟫_ℂ = if x = y then ((η.jsq q : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [inner_self_eq_norm_sq_to_K, norm_jv]; unfold jsq; push_cast; rfl
  · refine inner_eq_zero_of _ _ fun w => ?_
    by_contra hcon; push_neg at hcon
    obtain ⟨hs1, h1, h2⟩ := jv_support hc hcon.1
    obtain ⟨hs2, h3, h4⟩ := jv_support hc hcon.2
    have e1 := hs1 (Finset.mem_coe.2 h3)
    have e2 := hs1 (Finset.mem_coe.2 h4)
    have e3 := hs2 (Finset.mem_coe.2 h1)
    simp only [Iv, Set.mem_setOf_eq] at e1 e2 e3
    push_cast at e1 e2 e3
    omega

lemma xv_eq : η.xv q = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jv q 0 := rfl

/-- `‖𝗑‖² = ι`. -/
theorem norm_xv_sq (hqH : qᴴ = q) (hq0 : q ≠ 0) : ‖η.xv q‖ ^ 2 = η.iota q := by
  have hchi := chi_pos hqH hq0
  unfold xv iota jsq
  rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hchi.le]
  field_simp

lemma xv_mem_H0 (hc : η.Conserves q) : η.xv q ∈ H0 :=
  Submodule.smul_mem _ _ (jv_mem_H0 hc 0)

/-! ### lem:charge-current (i): the continuity equation -/

lemma toMat_three (x : ℤ) : toMat (x - 1) 3 (qv q x) = loc (1 : Fin 3) q := by
  rw [toMat_qv (by omega) (by push_cast; omega)]
  refine congrArg (fun j => loc j q) (Fin.ext ?_)
  show (x - (x - 1)).toNat = 1
  omega

lemma loc_three_padL (o : ℕ) (ho : o + 2 ≤ 3) (j : Fin 2) (j' : Fin 3) (hj : (j' : ℕ) = o + j)
    (b : ℤ) : loc j' q = padL d b 3 o 2 (loc j q) :=
  (padL_loc ho b j j' hj q).symm

/-- `[h_{x-1,x} + h_{x,x+1}, q_x]` on the frame `[x-1, x+1]`. -/
lemma HZ_three_comm (hc : η.Conserves q) (b : ℤ) :
    η.HZ b 3 * loc (1 : Fin 3) q - loc (1 : Fin 3) q * η.HZ b 3
      = Complex.I • (padL d b 3 1 2 (η.jcur2 q) - padL d b 3 0 2 (η.jcur2 q)) := by
  have hH : η.HZ b 3 = padL d b 3 0 2 η.h + padL d b 3 1 2 η.h := by
    unfold HZ
    have e : Finset.Ico b (b + ((3 : ℕ) : ℤ)) = {b, b + 1, b + 2} := by
      ext X; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    unfold bondF
    rw [dif_pos (by push_cast; omega), dif_pos (by push_cast; omega), dif_neg (by push_cast; omega),
      add_zero, show b - b = 0 by ring, show b + 1 - b = 1 by ring]
    rfl
  have e0 : loc (1 : Fin 3) q = padL d b 3 0 2 (loc 1 q) := loc_three_padL 0 (by omega) 1 1 rfl b
  have e1 : loc (1 : Fin 3) q = padL d b 3 1 2 (loc 0 q) := loc_three_padL 1 (by omega) 0 1 rfl b
  have hcons : η.h * loc 0 q - loc 0 q * η.h = Complex.I • η.jcur2 q := by
    unfold jcur2
    have := hc; unfold Conserves at this
    rw [Matrix.mul_add, Matrix.add_mul] at this
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
    have h2 : η.h * loc 0 q - loc 0 q * η.h = loc 1 q * η.h - η.h * loc 1 q := by
      rw [sub_eq_sub_iff_add_eq_add, this]; abel
    exact h2
  have hj : η.h * loc 1 q - loc 1 q * η.h = -(Complex.I • η.jcur2 q) := by
    unfold jcur2
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [hH, Matrix.add_mul, Matrix.mul_add]
  have a1 : padL d b 3 0 2 η.h * loc (1 : Fin 3) q - loc (1 : Fin 3) q * padL d b 3 0 2 η.h
      = -(Complex.I • padL d b 3 0 2 (η.jcur2 q)) := by
    rw [e0, ← padL_mul (by omega), ← padL_mul (by omega), ← map_sub, hj, map_neg, map_smul]
  have a2 : padL d b 3 1 2 η.h * loc (1 : Fin 3) q - loc (1 : Fin 3) q * padL d b 3 1 2 η.h
      = Complex.I • padL d b 3 1 2 (η.jcur2 q) := by
    rw [e1, ← padL_mul (by omega), ← padL_mul (by omega), ← map_sub, hcons, map_smul]
  rw [smul_sub]
  calc padL d b 3 0 2 η.h * loc 1 q + padL d b 3 1 2 η.h * loc 1 q
        - (loc 1 q * padL d b 3 0 2 η.h + loc 1 q * padL d b 3 1 2 η.h)
      = (padL d b 3 0 2 η.h * loc (1 : Fin 3) q - loc (1 : Fin 3) q * padL d b 3 0 2 η.h)
        + (padL d b 3 1 2 η.h * loc (1 : Fin 3) q - loc (1 : Fin 3) q * padL d b 3 1 2 η.h) := by
        abel
    _ = _ := by rw [a1, a2]; abel

/-- **lem:charge-current (i)**: `K q_x = i (j_x - j_{x-1})`. -/
theorem Kfun_qv (hc : η.Conserves q) (x : ℤ) :
    η.Kfun (qv q x) = Complex.I • (η.jv q x - η.jv q (x - 1)) := by
  have hm := qv_mem (q := q) x
  rw [η.Kfun_eq hm (b := x - 1) (L := 3) le_rfl (by push_cast; omega), KΛ_eq_emb, toMat_three,
    HZ_three_comm hc, emb_smul, emb_sub, emb_padL (by omega), emb_padL (by omega)]
  have e1 : x - 1 + ((1 : ℕ) : ℤ) = x := by push_cast; ring
  have e0 : x - 1 + ((0 : ℕ) : ℤ) = x - 1 := by push_cast; ring
  rw [e1, e0]; rfl

/-- The continuity equation (lem:charge-current): `d/dt U_t q_x = U_t (j_{x-1} - j_x)`. -/
theorem hasDerivAt_U_qv (hc : η.Conserves q) (x : ℤ) (t : ℝ) :
    HasDerivAt (fun t => η.U t (qv q x)) (η.U t (η.jv q (x - 1) - η.jv q x)) t := by
  have h : HasDerivAt (fun t => η.U t (qv q x)) (η.U t (Complex.I • η.Kfun (qv q x))) t :=
    η.hasDerivAt_U (⟨qv q x, mem_Loc_of_mem (qv_mem (q := q) x)⟩ : Loc d) t
  have e : Complex.I • η.Kfun (qv q x) = η.jv q (x - 1) - η.jv q x := by
    rw [Kfun_qv hc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
  rw [e] at h; exact h

/-! ### Decay of the charge correlations -/

lemma inner_qv_U (x : ℤ) (t : ℝ) (O : Hs d) :
    ⟪qv q x, η.U t O⟫_ℂ = ⟪qv q 0, η.U t (Sh (-x) O)⟫_ℂ := by
  have : qv q x = Sh x (qv q 0) := by rw [Sh_qv, zero_add]
  rw [this, inner_Sh_left, η.U_Sh]

theorem exists_corr_decay (hq : trace q = 0) {O : Hs d} (hO : O ∈ Loc d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : ℤ),
      ‖⟪qv q x, η.U t O⟫_ℂ‖ ≤ C * Real.exp (32 * η.M * |t| - |(x : ℝ)|) := by
  obtain ⟨C, hC, h⟩ := η.exists_decay (mem_Loc_of_mem (qv_mem (q := q) 0)) (qv_mem_H0 hq 0) hO
  refine ⟨C, hC, fun t x => ?_⟩
  rw [inner_qv_U]
  have := h t (-x)
  simpa using this

lemma summable_corr (hq : trace q = 0) {O : Hs d} (hO : O ∈ Loc d) (t : ℝ) :
    Summable fun x : ℤ => ⟪qv q x, η.U t O⟫_ℂ := by
  obtain ⟨C, hC, h⟩ := exists_corr_decay (η := η) hq hO
  refine Summable.of_norm_bounded
    (g := fun x : ℤ => C * Real.exp (32 * η.M * |t|) * Real.exp (-|(x : ℝ)|))
    (summable_exp_neg_abs.mul_left _) (fun x => ?_)
  have := h t x
  rwa [sub_eq_add_neg, Real.exp_add, ← mul_assoc] at this

/-! ### lem:symmetries -/

variable (η q) in
/-- **`c_t(x) = Re ⟨q_x, U_t q_0⟩ / χ`** (lem:symmetries). -/
def ct (t : ℝ) (x : ℤ) : ℝ := (⟪qv q x, η.U t (qv q 0)⟫_ℂ).re / chi q

/-- The decay of `c_t` (lem:symmetries): `|c_t(x)| ≤ C e^{32M|t|} e^{-|x|}`. -/
theorem ct_decay (hq : trace q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : ℤ),
      |η.ct q t x| ≤ C * Real.exp (32 * η.M * |t|) * Real.exp (-|(x : ℝ)|) := by
  obtain ⟨C, hC, h⟩ := exists_corr_decay (η := η) hq (mem_Loc_of_mem (qv_mem (q := q) 0))
  refine ⟨C / |chi q|, by positivity, fun t x => ?_⟩
  have h3 : |(⟪qv q x, η.U t (qv q 0)⟫_ℂ).re| ≤ C * Real.exp (32 * η.M * |t| - |(x : ℝ)|) :=
    (Complex.abs_re_le_norm _).trans (h t x)
  rw [sub_eq_add_neg, Real.exp_add] at h3
  unfold ct
  rw [abs_div]
  calc |(⟪qv q x, η.U t (qv q 0)⟫_ℂ).re| / |chi q|
      ≤ (C * (Real.exp (32 * η.M * |t|) * Real.exp (-|(x : ℝ)|))) / |chi q| :=
        div_le_div_of_nonneg_right h3 (abs_nonneg _)
    _ = C / |chi q| * Real.exp (32 * η.M * |t|) * Real.exp (-|(x : ℝ)|) := by ring

/-- **Field `ct_summable`**: `Σ_x (1 + x²)|c_t(x)| < ∞`. -/
theorem ct_summable (hq : trace q = 0) (t : ℝ) :
    Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * |η.ct q t x| := by
  obtain ⟨C, hC, h⟩ := ct_decay (η := η) (q := q) hq
  refine Summable.of_nonneg_of_le (fun x => by positivity)
    (fun x => mul_le_mul_of_nonneg_left (h t x) (by positivity))
    (summable_weight (C * Real.exp (32 * η.M * |t|)))

lemma hasDerivAt_corr (hc : η.Conserves q) (x : ℤ) (s : ℝ) :
    HasDerivAt (fun s => ⟪qv q x, η.U s (qv q 0)⟫_ℂ)
      (⟪qv q (x + 1), η.U s (η.jv q 0)⟫_ℂ - ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ) s := by
  have h := (hasDerivAt_const s (qv q x)).inner ℂ (hasDerivAt_U_qv hc 0 s)
  have e : ⟪qv q x, η.U s (η.jv q (0 - 1) - η.jv q 0)⟫_ℂ + ⟪(0 : Hs d), η.U s (qv q 0)⟫_ℂ
      = ⟪qv q (x + 1), η.U s (η.jv q 0)⟫_ℂ - ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ := by
    rw [inner_zero_left, add_zero, map_sub, inner_sub_right]
    apply congrArg (fun z : ℂ => z - ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ)
    have : η.jv q (0 - 1) = Sh (-1) (η.jv q 0) := by rw [Sh_jv, sub_eq_add_neg]
    rw [this, η.U_Sh, ← Sh_qv 1 x, inner_Sh_left]
  rw [← e]; exact h

lemma tsum_corr_shift (hq : trace q = 0) (s : ℝ) :
    ∑' x : ℤ, (⟪qv q (x + 1), η.U s (η.jv q 0)⟫_ℂ - ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ) = 0 := by
  have hbs : Summable fun x : ℤ => ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ :=
    summable_corr hq (jv_mem_Loc 0) s
  have hbs1 : Summable fun x : ℤ => ⟪qv q (x + 1), η.U s (η.jv q 0)⟫_ℂ :=
    summable_shift (f := fun x : ℤ => ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ) hbs
  rw [hbs1.tsum_sub hbs]
  have := tsum_shift (fun x : ℤ => ⟪qv q x, η.U s (η.jv q 0)⟫_ℂ)
  rw [this, sub_self]

lemma corr_zero (hqH : qᴴ = q) (hq : trace q = 0) (x : ℤ) :
    ⟪qv q x, η.U 0 (qv q 0)⟫_ℂ = if x = 0 then ((chi q : ℝ) : ℂ) else 0 := by
  rw [η.U_zero, inner_qv_qv hqH hq]

lemma hasDerivAt_tsum_corr (hc : η.Conserves q) (hqH : qᴴ = q) (hq : trace q = 0) (s : ℝ) :
    HasDerivAt (fun s => ∑' x : ℤ, ⟪qv q x, η.U s (qv q 0)⟫_ℂ) 0 s := by
  obtain ⟨C2, hC2, h2⟩ := exists_corr_decay (η := η) hq (jv_mem_Loc (η := η) (q := q) 0)
  have hsum0 : Summable fun x : ℤ => ⟪qv q x, η.U 0 (qv q 0)⟫_ℂ := by
    have : (fun x : ℤ => ⟪qv q x, η.U 0 (qv q 0)⟫_ℂ)
        = fun x : ℤ => if x = 0 then ((chi q : ℝ) : ℂ) else 0 := funext (corr_zero hqH hq)
    rw [this]
    exact (hasSum_ite_eq (0 : ℤ) ((chi q : ℝ) : ℂ)).summable
  have hs : s ∈ Set.Ioo (-(|s| + 1)) (|s| + 1) := by
    rw [Set.mem_Ioo, ← abs_lt]; linarith
  have hus : Summable fun x : ℤ => C2 * Real.exp (32 * η.M * (|s| + 1)) *
      (Real.exp (-|(((x + 1 : ℤ)) : ℝ)|) + Real.exp (-|(x : ℝ)|)) := by
    have s1 : Summable fun x : ℤ => Real.exp (-|(((x + 1 : ℤ)) : ℝ)|) :=
      summable_shift (f := fun x : ℤ => Real.exp (-|(x : ℝ)|)) summable_exp_neg_abs
    exact (s1.add summable_exp_neg_abs).mul_left _
  have hbb : ∀ (x : ℤ) (y : ℝ), y ∈ Set.Ioo (-(|s| + 1)) (|s| + 1) →
      ‖⟪qv q x, η.U y (η.jv q 0)⟫_ℂ‖
        ≤ C2 * Real.exp (32 * η.M * (|s| + 1)) * Real.exp (-|(x : ℝ)|) := by
    intro x y hy
    have h3 := h2 y x
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc] at h3
    refine h3.trans ?_
    have hyT : |y| ≤ |s| + 1 := (abs_lt.2 hy).le
    have hM := η.M_pos
    have : Real.exp (32 * η.M * |y|) ≤ Real.exp (32 * η.M * (|s| + 1)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hp := Real.exp_pos (-|(x : ℝ)|)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC2) hp.le
  have := hasDerivAt_tsum_of_isPreconnected
    (g := fun (x : ℤ) (s : ℝ) => ⟪qv q x, η.U s (qv q 0)⟫_ℂ)
    (g' := fun (x : ℤ) (y : ℝ) => ⟪qv q (x + 1), η.U y (η.jv q 0)⟫_ℂ
      - ⟪qv q x, η.U y (η.jv q 0)⟫_ℂ)
    hus isOpen_Ioo isPreconnected_Ioo (fun x y _ => hasDerivAt_corr hc x y) (fun x y hy => by
      have a1 := hbb (x + 1) y hy
      have a2 := hbb x y hy
      refine (norm_sub_le _ _).trans ?_
      linarith) (y₀ := 0) (by rw [Set.mem_Ioo]; constructor <;> linarith [abs_nonneg s])
    hsum0 hs
  rw [tsum_corr_shift hq s] at this
  exact this

/-- `Σ_x ⟨q_x, U_t q_0⟩ = χ` (conservation of the total charge). -/
theorem tsum_corr (hc : η.Conserves q) (hqH : qᴴ = q) (hq : trace q = 0) (t : ℝ) :
    ∑' x : ℤ, ⟪qv q x, η.U t (qv q 0)⟫_ℂ = ((chi q : ℝ) : ℂ) := by
  have hconst : (∑' x : ℤ, ⟪qv q x, η.U t (qv q 0)⟫_ℂ)
      = ∑' x : ℤ, ⟪qv q x, η.U 0 (qv q 0)⟫_ℂ :=
    is_const_of_deriv_eq_zero (fun s => (hasDerivAt_tsum_corr hc hqH hq s).differentiableAt)
      (fun s => (hasDerivAt_tsum_corr hc hqH hq s).deriv) t 0
  rw [hconst, tsum_congr (corr_zero hqH hq), tsum_ite_eq]

/-- **Field `ct_sum`** (`Σ_x c_t(x) = 1`, lem:symmetries). -/
theorem ct_sum (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ∑' x : ℤ, η.ct q t x = 1 := by
  have hchi := chi_pos hqH hq0
  have hsumt : Summable fun x : ℤ => ⟪qv q x, η.U t (qv q 0)⟫_ℂ :=
    summable_corr hq (mem_Loc_of_mem (qv_mem (q := q) 0)) t
  have hre : ∑' x : ℤ, (⟪qv q x, η.U t (qv q 0)⟫_ℂ).re = chi q := by
    have := Complex.reCLM.map_tsum hsumt
    rw [tsum_corr hc hqH hq] at this
    simpa using this.symm
  unfold ct
  rw [tsum_div_const, hre, div_self hchi.ne']

end Bond

end Kpz.Setting
