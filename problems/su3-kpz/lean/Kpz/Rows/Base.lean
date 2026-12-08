import Kpz.Setting.Local
import Kpz.CurrentBound.Fresh
import Kpz.CurrentBound.Channel

/-!
# Generic helpers for the transfer rows

Facts used by the rows of every unitary gate (`Kpz/Rows/Gate.lean`,
`Kpz/Rows/Row.lean`) that do not involve a gate:

* the operator `R(u) = (u + iZ)/√(u² + W)` built from abstract generators (`Rop_congr`,
  `map_Rop`, `commute_Rop`, `commute_star_Rop`);
* site operators on `Fin r` and their extension by `1` to `ℤ` (`rk`, `ext1`, `tpv_rk_succ`);
* partial traces over the auxiliary space (`trace_mul_ptrA`, `ptrA_add`, `ptrS_siteHom`,
  `hn_sq_pyth`) and the normalized Hilbert–Schmidt norm (`card_Cfg`, `nrmA_Fv`);
* supports of words and local operators (`apply_eq_zero_of_suppIn`, `Iv_subset`, `toMat_EL`,
  `emb_mem_Iic`, `emb_mem_Ici`) and the input and output letters `lin w`, `lout w` of a word.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

/-! ### Generic facts -/

section Generic

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {d s : ℕ}

lemma Rop_congr {L L' : GlRel A d s} {U U' : MU A (Fin d)} (hL : ∀ a b, L.g a b = L'.g a b)
    (hU : ∀ a b, U.E a b = U'.E a b) (u : ℝ) : Rop L U u = Rop L' U' u := by
  unfold Rop Zop Xop MU.blk
  simp only [hL, hU]

lemma map_Rop (f : A →ₐ[ℂ] B) (L : GlRel A d s) (U : MU A (Fin d)) (u : ℝ) :
    f (Rop L U u) = Rop (L.map f) (U.map f) u := by
  unfold Rop Zop Xop MU.blk
  simp only [map_smul, map_add, map_sub, map_one, map_sum, map_mul, GlRel.map_g, MU.map_E]

lemma commute_Zop {L : GlRel A d s} {U : MU A (Fin d)} {x : A}
    (hL : ∀ a b, Commute x (L.g a b)) (hU : ∀ a b, Commute x (U.E a b)) :
    Commute x (Zop L U) := by
  unfold Zop Xop MU.blk
  refine Commute.sub_right ?_ (Commute.smul_right (Commute.one_right x) _)
  exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (hL b a).mul_right (hU a b)

lemma commute_Rop {L : GlRel A d s} {U : MU A (Fin d)} {x : A}
    (hL : ∀ a b, Commute x (L.g a b)) (hU : ∀ a b, Commute x (U.E a b)) (u : ℝ) :
    Commute x (Rop L U u) := by
  unfold Rop
  exact Commute.smul_right (Commute.add_right (Commute.smul_right (Commute.one_right x) _)
    (Commute.smul_right (commute_Zop hL hU) _)) _

lemma ptr_congr {n : Type*} [Fintype n] [DecidableEq n] {U U' : MU A n}
    (h : ∀ a b, U.E a b = U'.E a b) (x : A) : U.ptr x = U'.ptr x := by
  unfold MU.ptr; simp only [h]

end Generic

section StarGen

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] {d s : ℕ}

lemma commute_star_Rop {L : GlRel A d s} {U : MU A (Fin d)} (hg : StarG L) (hU' : StarU U)
    (hc : CommU L U) {x : A}
    (hL : ∀ a b, Commute x (L.g a b)) (hU : ∀ a b, Commute x (U.E a b)) (u : ℝ) :
    Commute x (star (Rop L U u)) := by
  rw [star_R hg hU' hc]
  exact Commute.smul_right (Commute.add_right (Commute.smul_right (Commute.one_right x) _)
    (Commute.smul_right (commute_Zop hL hU) _)) _

end StarGen

/-! ### Site operators on an interval -/

section Sites

variable {d r : ℕ}

/-- `gs` on the sites `j < k`, `1` elsewhere. -/
def rk (k : ℕ) (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) : Fin r → Matrix (Fin d) (Fin d) ℂ :=
  fun j => if (j : ℕ) < k then gs j else 1

/-- Extension by `1` of a family of site operators on `Fin r` to `ℤ`. -/
def ext1 (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) (x : ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  if h : 0 ≤ x ∧ x < r then gs ⟨x.toNat, by omega⟩ else 1

lemma ext1_nat (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : k < r) :
    ext1 gs ((0 : ℤ) + k) = gs ⟨k, hk⟩ := by
  rw [ext1, dif_pos (by omega)]; simp

lemma rk_self (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) : rk r gs = gs := by
  funext j; simp [rk, j.isLt]

lemma tpv_rk_zero (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) : tpv (rk 0 gs) = 1 := by
  have : rk 0 gs = fun _ => 1 := by funext j; simp [rk]
  rw [this, tpv_one]

lemma tpv_rk_succ (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k < r) :
    tpv (rk (k + 1) gs) = loc ⟨k, hk⟩ (gs ⟨k, hk⟩) * tpv (rk k gs) := by
  rw [loc_mul_tpv]
  refine congrArg tpv (funext fun i => ?_)
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp [rk]
  · rw [Function.update_of_ne h]
    have : (i : ℕ) ≠ k := fun h' => h (Fin.ext h')
    simp only [rk]
    split_ifs <;> first | rfl | omega

lemma loc_commute_tpv_rk (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k < r)
    (o : Matrix (Fin d) (Fin d) ℂ) : Commute (loc ⟨k, hk⟩ o) (tpv (rk k gs)) := by
  refine comm_tpv (univ.erase ⟨k, hk⟩) (fun i hi => comm_loc_of_ne (Ne.symm (ne_of_mem_erase hi)) o)
    (rk k gs) (fun i hi => ?_)
  have : i = ⟨k, hk⟩ := by by_contra h; exact hi (mem_erase.2 ⟨h, mem_univ _⟩)
  subst this; simp [rk]

lemma loc_comm_eu {i j : Fin r} (hij : i ≠ j) (o : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    loc i o * loc j (eu a b) = loc j (eu a b) * loc i o := loc_comm hij _ _

lemma card_Cfg : (Fintype.card (Cfg d r) : ℝ) = (d : ℝ) ^ r := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring

end Sites

/-! ### Partial traces over the auxiliary space -/

section PtrA

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma trace_mul_ptrA [Nonempty α] (W : Matrix β β ℂ) (Z : Matrix (α × β) (α × β) ℂ) :
    trace (W * ptrA Z) = (Fintype.card α : ℂ)⁻¹ * trace (siteHom α β W * Z) := by
  have hV : ((stdMU α).map (auxHom α β)).Comm (siteHom α β W) := fun a b => by
    rw [MU.map_E]; exact (aux_site_comm _ _).symm
  have h := ((stdMU α).map (auxHom α β)).trace_ptr (siteHom α β W * Z)
  rw [((stdMU α).map (auxHom α β)).ptr_mul_left hV, stdMU_ptr, ← map_mul, trace_siteHom] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma ptrA_conjTranspose (Z : Matrix (α × β) (α × β) ℂ) : (ptrA Z)ᴴ = ptrA Zᴴ := by
  ext c c'
  simp only [conjTranspose_apply, ptrA, star_mul', star_sum, star_inv₀, star_natCast]

lemma ptrA_add (Z Z' : Matrix (α × β) (α × β) ℂ) : ptrA (Z + Z') = ptrA Z + ptrA Z' := by
  ext c c'; simp only [ptrA, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

lemma ptrA_smul (x : ℂ) (Z : Matrix (α × β) (α × β) ℂ) : ptrA (x • Z) = x • ptrA Z := by
  ext c c'; simp only [ptrA, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma hn_auxHom (M : Matrix α α ℂ) :
    hn (auxHom α β M) = Real.sqrt (Fintype.card β) * hn M := by
  have h : hn (auxHom α β M) ^ 2 = (Real.sqrt (Fintype.card β) * hn M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hn_sq, hn_sq, conjTranspose_auxHom,
      ← map_mul, trace_auxHom]
    simp
  exact (pow_left_inj₀ (hn_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hn_nonneg _))
    two_ne_zero).mp h

lemma ptrS_siteHom (Y : Matrix β β ℂ) :
    ptrS (siteHom α β Y) = ((Fintype.card β : ℂ)⁻¹ * trace Y) • (1 : Matrix α α ℂ) := by
  ext i i'
  simp only [ptrS, siteHom_apply, kronecker_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, trace,
    diag_apply]
  split_ifs <;> simp

lemma trace_ptrS (Z : Matrix (α × β) (α × β) ℂ) :
    trace (ptrS Z) = (Fintype.card β : ℂ)⁻¹ * trace Z := by
  simp only [trace, diag_apply, ptrS, Fintype.sum_prod_type, Finset.mul_sum]

lemma trace_cyc4 {n : Type*} [Fintype n] [DecidableEq n] (A B C D : Matrix n n ℂ) :
    trace (A * (B * C * D)) = trace (C * (D * A * B)) := by
  rw [show A * (B * C * D) = (A * B) * (C * D) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `‖Z‖² = ‖Z - 1 ⊗ τ_A Z‖² + ‖1 ⊗ τ_A Z‖²`. -/
lemma hn_sq_pyth [Nonempty α] (Z : Matrix (α × β) (α × β) ℂ) :
    hn Z ^ 2 = hn (Z - siteHom α β (ptrA Z)) ^ 2 + hn (siteHom α β (ptrA Z)) ^ 2 := by
  set P := ptrA Z
  set S := siteHom α β P
  have hA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e1 : trace (Sᴴ * Z) = (Fintype.card α : ℂ) * trace (Pᴴ * P) := by
    have h := trace_mul_ptrA (α := α) Pᴴ Z
    rw [conjTranspose_siteHom, h, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  have e2 : trace (Sᴴ * S) = (Fintype.card α : ℂ) * trace (Pᴴ * P) := by
    rw [conjTranspose_siteHom, ← map_mul, trace_siteHom]
  have e3 : trace (Zᴴ * S) = star (trace (Sᴴ * Z)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have ex : (Z - S)ᴴ * (Z - S) = Zᴴ * Z - Zᴴ * S - (Sᴴ * Z - Sᴴ * S) := by
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub]
  rw [hn_sq, hn_sq, hn_sq, ex, trace_sub, trace_sub, trace_sub, e3, e1, e2]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
  ring

end PtrA

section Words

variable {d r : ℕ} [NeZero d]

lemma nrmA_Fv (v : Fin r → Lt d) : nrmA (Fv v) = 1 := by
  have h := sum_norm_cf_sq (Fv v)
  simp only [cf_Fv] at h
  rw [Finset.sum_eq_single v (fun v' _ hv' => by rw [if_neg hv']; simp) (by simp),
    if_pos rfl] at h
  have : nrmA (Fv v) ^ 2 = 1 := by rw [← h]; simp
  have h0 : 0 ≤ nrmA (Fv v) := Real.sqrt_nonneg _
  nlinarith

/-! ### Helpers on supports -/

lemma apply_eq_zero_of_suppIn {Λ : Set ℤ} {w : Word d} (hw : SuppIn Λ w) {x : ℤ} (hx : x ∉ Λ) :
    w x = 0 := by
  by_contra h; exact hx (hw (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h)))

lemma Iv_subset {a a' : ℤ} {k k' : ℕ} (h1 : a' ≤ a) (h2 : a + k ≤ a' + k') : Iv a k ⊆ Iv a' k' := by
  intro x hx; simp only [Iv, Set.mem_setOf_eq] at hx ⊢; omega

lemma Iv_subset_Iic (a : ℤ) (r : ℕ) : Iv a r ⊆ Set.Iic (a + r - 1) := by
  intro x hx; simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢; omega

lemma Iv_subset_Ici (a : ℤ) (r : ℕ) : Iv a r ⊆ Set.Ici a := fun _ hx => hx.1

lemma suppIn_shW {a : ℤ} {k : ℕ} {w : Word d} (hw : SuppIn (Iv a k) w) (n : ℤ) :
    SuppIn (Iv (a + n) k) (shW n w) := by
  intro x hx
  have hx' : x - n ∈ (w.support : Set ℤ) := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← shW_apply]
    exact Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hx)
  have := hw hx'
  simp only [Iv, Set.mem_setOf_eq] at this ⊢; omega

lemma wd_zero (a : ℤ) (r : ℕ) : wd a (0 : Fin r → Lt d) = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [wd_apply, wfun]; split_ifs <;> rfl

lemma rst_eq_zero_iff {a : ℤ} {r : ℕ} {w : Word d} (hw : SuppIn (Iv a r) w) :
    rst a r w = 0 ↔ w = 0 := by
  constructor
  · intro h; rw [← wd_rst hw, h, wd_zero]
  · rintro rfl; rfl

lemma emb_apply_of {a : ℤ} {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) {w : Word d}
    (hw : SuppIn (Iv a r) w) : (emb a r Y : Word d → ℂ) w = cf (rst a r w) Y := by
  conv_lhs => rw [← wd_rst hw]
  exact emb_apply_wd a Y _

lemma toMat_EL (a : ℤ) (r : ℕ) (x : Hs d) : toMat a r (EL (Iv a r) x) = toMat a r x := by
  rw [← emb_toMat, toMat_emb]

lemma inner_eq_sum_of (x y : Hs d) (F : Finset (Word d)) (h : ∀ w ∉ F, x w = 0 ∨ y w = 0) :
    ⟪x, y⟫_ℂ = ∑ w ∈ F, conj (x w) * y w := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [RCLike.inner_apply, mul_comm]
  · intro w hw; rcases h w hw with h | h <;> simp [RCLike.inner_apply, h]

/-! ### Input and output letters of a word -/

/-- Input letters `x ↦ f_{w(x)}`. -/
def lin (w : Word d) (x : ℤ) : Matrix (Fin d) (Fin d) ℂ := fL (w x)

/-- Output letters `x ↦ f_{w(x)}^*`. -/
def lout (w : Word d) (x : ℤ) : Matrix (Fin d) (Fin d) ℂ := (fL (w x))ᴴ

lemma lin_of_eq_zero {w : Word d} {x : ℤ} (h : w x = 0) : lin w x = 1 := by
  rw [lin, h, fL_zero]

lemma lout_of_eq_zero {w : Word d} {x : ℤ} (h : w x = 0) : lout w x = 1 := by
  rw [lout, h, fL_zero, conjTranspose_one]

lemma lin_eq_ext1 {a : ℤ} {r : ℕ} {w : Word d} (hw : SuppIn (Iv a r) w) :
    lin w = fun x => ext1 (fun j : Fin r => fL (rst a r w j)) (x - a) := by
  funext x
  unfold ext1
  by_cases h : 0 ≤ x - a ∧ x - a < r
  · rw [dif_pos h]
    show fL (w x) = fL (w (a + (((x - a).toNat : ℕ) : ℤ)))
    rw [show a + (((x - a).toNat : ℕ) : ℤ) = x by omega]
  · rw [dif_neg h]
    exact lin_of_eq_zero (apply_eq_zero_of_suppIn hw (by simp only [Iv, Set.mem_setOf_eq]; omega))

lemma lout_eq_ext1 {a : ℤ} {r : ℕ} {w : Word d} (hw : SuppIn (Iv a r) w) :
    lout w = fun x => ext1 (fun j : Fin r => (fL (rst a r w j))ᴴ) (x - a) := by
  funext x
  unfold ext1
  by_cases h : 0 ≤ x - a ∧ x - a < r
  · rw [dif_pos h]
    show (fL (w x))ᴴ = (fL (w (a + (((x - a).toNat : ℕ) : ℤ))))ᴴ
    rw [show a + (((x - a).toNat : ℕ) : ℤ) = x by omega]
  · rw [dif_neg h]
    exact lout_of_eq_zero (apply_eq_zero_of_suppIn hw (by simp only [Iv, Set.mem_setOf_eq]; omega))

lemma support_nonempty_of {Λ : Set ℤ} {w : Word d} (hw : ¬ SuppIn Λ w) : w.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hw (by intro x hx; rw [h] at hx; simp at hx)

lemma emb_mem_Iic (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb a r Y ∈ HL (Set.Iic (a + r - 1)) := HL_mono (Iv_subset_Iic a r) (emb_mem a Y)

lemma emb_mem_Ici (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb a r Y ∈ HL (Set.Ici a) := HL_mono (Iv_subset_Ici a r) (emb_mem a Y)

end Words

end Kpz.Rows
