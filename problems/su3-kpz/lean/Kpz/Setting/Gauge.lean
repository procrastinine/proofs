import Kpz.Rows.Bridge
import Kpz.Rows.Reality
import Kpz.Rows.SwapCommute

/-!
# Global `U(d)` covariance on `ℋ`: the WLOG "`q` real diagonal"

The manuscript reduces to a real diagonal charge `q` ("we may take `q` real diagonal",
proof of lem:reality and introduction of sec:current) by global `U(d)` covariance. This file proves that reduction on `ℋ`.

* `Gam G hG` (`G G^* = 1`) is `Γ_g`, conjugation by `g^{⊗ℤ}`. On words it acts through the
  product kernel `kW G w' w = ∏_x ⟨f_{w'(x)}, G f_{w(x)} G^*⟩`, which vanishes unless
  `supp w = supp w'`. Its finite-volume form is
  `toMat_Gam : toMat_I (Γ_g x) = g^{⊗I} toMat_I(x) g^{*⊗I}` on every interval `I`.
* `GamE` is `Γ_g` as a linear isometry equivalence of `ℋ`, with inverse `Γ_{g^*}`, so
  `Γ_g` is unitary.
* `Gam_EL`, `Gam_Sh`, `Gam_Trow`, `Gam_TrowA`: `Γ_g` commutes with `E_Λ`, `𝖲`,
  `T_{s,u}` and `T_{s,u}^*`, for every rapidity `u`. The rows commute with it because
  `π_s(g) ⊗ g^{⊗I}` commutes with the gates (`TcU_tp`, `TcA_tp` in `Kpz/Rows/Reality.lean`,
  built on `Kpz.Lax`'s `Block/Covariance.lean`).
* `Gam_qv`, `Gam_jv`, `Gam_xv`, `Gam_ev`: `Γ_g q_x(q) = q_x(gqg^*)`, and the same for
  `j_x`, `𝗑` and `e`.
* `inner_Trow_pow_Gam`, `inner_xv_Trow_pow_Sh_conj`: the moments
  `⟨x, T^n 𝖲^m y⟩` are unchanged under `q ↦ gqg^*`. This is the input needed to
  transfer spectral measures.
* `exists_unitary_real_diag` (Mathlib's spectral theorem): every traceless Hermitian `q` has a
  unitary `g` with `gqg^*` real diagonal and traceless.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### The word kernel -/

section Kernel

variable {G : Matrix (Fin d) (Fin d) ℂ}

/-- The one-letter kernel `d^{-1} Tr(f_{a'}^* G f_a G^*)`. -/
def kL (G : Matrix (Fin d) (Fin d) ℂ) (a' a : Lt d) : ℂ := cL a' (G * fL a * Gᴴ)

lemma cL_zero (A : Matrix (Fin d) (Fin d) ℂ) : cL 0 A = (d : ℂ)⁻¹ * trace A := by
  unfold cL; rw [fL_zero, conjTranspose_one, Matrix.one_mul]

lemma kL_zero_left (hG : G * Gᴴ = 1) {a : Lt d} (ha : a ≠ 0) : kL G 0 a = 0 := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  unfold kL
  rw [cL_zero, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hG', Matrix.mul_one,
    trace_fL_of_ne ha, mul_zero]

lemma kL_zero_right (hG : G * Gᴴ = 1) (a' : Lt d) : kL G a' 0 = if a' = 0 then 1 else 0 := by
  unfold kL; rw [fL_zero, Matrix.mul_one, hG, cL_one]

lemma kL_zero_zero (hG : G * Gᴴ = 1) : kL G 0 0 = 1 := by rw [kL_zero_right hG, if_pos rfl]

/-- The word kernel `∏_x d^{-1} Tr(f_{w'(x)}^* G f_{w(x)} G^*)` of `Γ_g`. -/
def kW (G : Matrix (Fin d) (Fin d) ℂ) (w' w : Word d) : ℂ :=
  ∏ x ∈ w'.support ∪ w.support, kL G (w' x) (w x)

lemma kW_eq_prod (hG : G * Gᴴ = 1) {w' w : Word d} {S : Finset ℤ}
    (hS : w'.support ∪ w.support ⊆ S) : kW G w' w = ∏ x ∈ S, kL G (w' x) (w x) := by
  unfold kW
  refine Finset.prod_subset hS fun x _ hx => ?_
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hx
  rw [hx.1, hx.2, kL_zero_zero hG]

/-- The kernel vanishes unless the two words have the same support. -/
lemma support_eq_of_kW_ne (hG : G * Gᴴ = 1) {w' w : Word d} (h : kW G w' w ≠ 0) :
    w.support = w'.support := by
  ext x
  simp only [Finsupp.mem_support_iff]
  by_cases hx : x ∈ w'.support ∪ w.support
  · have hf : kL G (w' x) (w x) ≠ 0 := fun h0 => h (Finset.prod_eq_zero hx h0)
    constructor
    · intro hw hw'; rw [hw'] at hf; exact hf (kL_zero_left hG hw)
    · intro hw' hw; rw [hw, kL_zero_right hG, if_neg hw'] at hf; exact hf rfl
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hx
    simp [hx.1, hx.2]

lemma suppIn_iff_of_kW_ne (hG : G * Gᴴ = 1) {Λ : Set ℤ} {w' w : Word d} (h : kW G w' w ≠ 0) :
    SuppIn Λ w ↔ SuppIn Λ w' := by
  unfold SuppIn; rw [support_eq_of_kW_ne hG h]

lemma kW_wd (hG : G * Gᴴ = 1) {r : ℕ} (a : ℤ) (v' v : Fin r → Lt d) :
    kW G (wd a v') (wd a v) = ∏ j, kL G (v' j) (v j) := by
  have hS : (wd a v').support ∪ (wd a v).support ⊆ Finset.univ.image (fun j : Fin r => a + j) := by
    intro x hx
    have hI : x ∈ Iv a r := by
      rcases Finset.mem_union.1 hx with h | h
      · exact wd_supp a v' (Finset.mem_coe.2 h)
      · exact wd_supp a v (Finset.mem_coe.2 h)
    simp only [Iv, Set.mem_setOf_eq] at hI
    refine Finset.mem_image.2 ⟨⟨(x - a).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    show a + (((x - a).toNat : ℕ) : ℤ) = x
    omega
  rw [kW_eq_prod hG hS, Finset.prod_image (fun i _ j _ h => Fin.ext (by simpa using h))]
  simp only [wd_apply_add]

lemma cf_conj_Fv {r : ℕ} (v' v : Fin r → Lt d) :
    cf v' (tp G * Fv v * tp Gᴴ) = ∏ j, kL G (v' j) (v j) := by
  unfold tp Fv; rw [tpv_mul, tpv_mul, cf_tpv]; rfl

lemma sum_eq_of_iff {A B : Finset (Word d)} (f : Word d → ℂ)
    (h : ∀ w, f w ≠ 0 → (w ∈ A ↔ w ∈ B)) : ∑ w ∈ A, f w = ∑ w ∈ B, f w := by
  have hA : ∑ w ∈ A, f w = ∑ w ∈ A ∪ B, f w :=
    Finset.sum_subset Finset.subset_union_left fun w hw hwA => by
      by_contra hf
      exact hwA ((h w hf).2 ((Finset.mem_union.1 hw).resolve_left hwA))
  have hB : ∑ w ∈ B, f w = ∑ w ∈ A ∪ B, f w :=
    Finset.sum_subset Finset.subset_union_right fun w hw hwB => by
      by_contra hf
      exact hwB ((h w hf).1 ((Finset.mem_union.1 hw).resolve_right hwB))
  rw [hA, hB]

/-- The coefficient of `Γ_g x` at the word `w'`. -/
def GamF (G : Matrix (Fin d) (Fin d) ℂ) (x : Hs d) (w' : Word d) : ℂ :=
  ∑ w ∈ wds (-(bd w' : ℤ)) (2 * bd w' + 1), kW G w' w * x w

/-- Any interval containing `w'` computes the coefficient. -/
lemma GamF_eq (hG : G * Gᴴ = 1) (x : Hs d) {w' : Word d} {a : ℤ} {r : ℕ}
    (hw' : SuppIn (Iv a r) w') : GamF G x w' = ∑ w ∈ wds a r, kW G w' w * x w := by
  unfold GamF
  refine sum_eq_of_iff _ fun w hw => ?_
  have hK : kW G w' w ≠ 0 := left_ne_zero_of_mul hw
  rw [mem_wds, mem_wds, suppIn_iff_of_kW_ne hG hK, suppIn_iff_of_kW_ne hG hK]
  exact ⟨fun _ => hw', fun _ => suppIn_bd w' le_rfl⟩

lemma GamF_wd (hG : G * Gᴴ = 1) {r : ℕ} (x : Hs d) (a : ℤ) (v' : Fin r → Lt d) :
    GamF G x (wd a v') = cf v' (tp G * toMat a r x * tp Gᴴ) := by
  rw [GamF_eq hG x (wd_supp a v'), wds, Finset.sum_image (fun v _ v'' _ h => wd_injective a h)]
  unfold toMat
  rw [Finset.mul_sum, Finset.sum_mul, cf_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, cf_smul, cf_conj_Fv, kW_wd hG]
  ring

lemma GamF_add (x y : Hs d) (w' : Word d) : GamF G (x + y) w' = GamF G x w' + GamF G y w' := by
  unfold GamF; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lp.coeFn_add, Pi.add_apply, mul_add]

lemma GamF_smul (c : ℂ) (x : Hs d) (w' : Word d) : GamF G (c • x) w' = c * GamF G x w' := by
  unfold GamF; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Unitary conjugation preserves the normalized Hilbert–Schmidt norm. -/
lemma nrmA_conj (hG : G * Gᴴ = 1) {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    nrmA (tp G * Y * tp Gᴴ) = nrmA Y := by
  have hu : (tp Gᴴ : Matrix (Cfg d r) (Cfg d r) ℂ) * tp G = 1 := by
    rw [tp_mul, mul_eq_one_comm.mp hG, tp_one]
  have e : trace ((tp G * Y * tp Gᴴ)ᴴ * (tp G * Y * tp Gᴴ)) = trace (Yᴴ * Y) := by
    calc trace ((tp G * Y * tp Gᴴ)ᴴ * (tp G * Y * tp Gᴴ))
        = trace (tp G * (Yᴴ * Y) * tp Gᴴ) := by
          congr 1
          rw [conjTranspose_mul, conjTranspose_mul, tp_conjTranspose, tp_conjTranspose,
            conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (tp Gᴴ) (tp G), hu, Matrix.one_mul]
      _ = trace (Yᴴ * Y) := by rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  unfold nrmA; rw [e]

lemma sum_GamF_sq_le (hG : G * Gᴴ = 1) (x : Hs d) (S : Finset (Word d)) :
    ∑ w' ∈ S, ‖GamF G x w'‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set N : ℕ := S.sup bd
  set a : ℤ := -(N : ℤ)
  have hinj : ∀ v ∈ (Finset.univ : Finset (Fin (2 * N + 1) → Lt d)),
      ∀ v'' ∈ (Finset.univ : Finset (Fin (2 * N + 1) → Lt d)), wd a v = wd a v'' → v = v'' :=
    fun v _ v'' _ h => wd_injective a h
  have hS : S ⊆ wds a (2 * N + 1) := fun w' hw' => mem_wds.2 (suppIn_bd w' (Finset.le_sup hw'))
  calc ∑ w' ∈ S, ‖GamF G x w'‖ ^ 2 ≤ ∑ w' ∈ wds a (2 * N + 1), ‖GamF G x w'‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
    _ = ∑ v' : Fin (2 * N + 1) → Lt d, ‖cf v' (tp G * toMat a (2 * N + 1) x * tp Gᴴ)‖ ^ 2 := by
        rw [wds, Finset.sum_image hinj]
        simp_rw [GamF_wd hG]
    _ = nrmA (toMat a (2 * N + 1) x) ^ 2 := by rw [sum_norm_cf_sq, nrmA_conj hG]
    _ = ∑ v : Fin (2 * N + 1) → Lt d, ‖x (wd a v)‖ ^ 2 := by
        rw [← sum_norm_cf_sq]; simp_rw [cf_toMat]
    _ ≤ ‖x‖ ^ 2 := by
        have := sum_le_norm_sq x (wds a (2 * N + 1))
        rwa [wds, Finset.sum_image hinj] at this

end Kernel

/-! ### `Γ_g` on `ℋ` -/

section Gam

variable {G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1)

/-- `Γ_g` as a linear map. -/
def GamL : Hs d →ₗ[ℂ] Hs d where
  toFun x := ⟨GamF G x, memℓp2 _ (‖x‖ ^ 2) (sum_GamF_sq_le hG x)⟩
  map_add' x y := ext_coef fun w' => by
    rw [lp.coeFn_add, Pi.add_apply]; exact GamF_add x y w'
  map_smul' c x := ext_coef fun w' => by
    rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; exact GamF_smul c x w'

/-- **`Γ_g`**: conjugation by `g^{⊗ℤ}` on `ℋ` (`G = g`, `G G^* = 1`). -/
def Gam : Hs d →L[ℂ] Hs d :=
  (GamL hG).mkContinuous 1 fun x => by
    rw [one_mul]
    exact norm_le_of_sums _ (norm_nonneg x) fun S => sum_GamF_sq_le hG x S

lemma Gam_apply (x : Hs d) (w' : Word d) : (Gam hG x : Word d → ℂ) w' = GamF G x w' := rfl

lemma norm_Gam_le (x : Hs d) : ‖Gam hG x‖ ≤ ‖x‖ :=
  norm_le_of_sums _ (norm_nonneg x) fun S => sum_GamF_sq_le hG x S

/-- **`Γ_g` on `Alg_I`**: `toMat_I(Γ_g x) = g^{⊗I} toMat_I(x) g^{*⊗I}`. -/
theorem toMat_Gam (a : ℤ) (r : ℕ) (x : Hs d) :
    toMat a r (Gam hG x) = tp G * toMat a r x * tp Gᴴ :=
  ext_cf fun v => by rw [cf_toMat, Gam_apply, GamF_wd hG]

/-- `Γ_g` preserves `ℋ_Λ`. -/
theorem Gam_mem_HL {Λ : Set ℤ} {x : Hs d} (hx : x ∈ HL Λ) : Gam hG x ∈ HL Λ :=
  mem_HL.2 fun w' hw' => by
    rw [Gam_apply]; unfold GamF
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hK : kW G w' w = 0
    · rw [hK, zero_mul]
    · rw [hx w (by rwa [suppIn_iff_of_kW_ne hG hK]), mul_zero]

theorem Gam_emb (a : ℤ) {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Gam hG (emb a r Y) = emb a r (tp G * Y * tp Gᴴ) := by
  rw [← emb_eq_of_mem (Gam_mem_HL hG (emb_mem a Y)), toMat_Gam, toMat_emb]

/-- `Γ_g E_Λ = E_Λ Γ_g`. -/
theorem Gam_EL (Λ : Set ℤ) (x : Hs d) : Gam hG (EL Λ x) = EL Λ (Gam hG x) := by
  refine ext_coef fun w' => ?_
  by_cases hw' : SuppIn Λ w'
  · have e : (EL Λ (Gam hG x) : Word d → ℂ) w' = (Gam hG x : Word d → ℂ) w' := by
      rw [EL, cproj_apply_pos _ hw']
    rw [e, Gam_apply, Gam_apply]; unfold GamF
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hK : kW G w' w = 0
    · rw [hK, zero_mul, zero_mul]
    · rw [EL, cproj_apply_pos _ ((suppIn_iff_of_kW_ne hG hK).2 hw')]
  · have e : (EL Λ (Gam hG x) : Word d → ℂ) w' = 0 := by rw [EL, cproj_apply_neg _ hw']
    rw [e]
    exact Gam_mem_HL hG (EL_mem Λ x) w' hw'

lemma unit_inv (hG : G * Gᴴ = 1) : Gᴴ * Gᴴᴴ = 1 := by
  rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hG

theorem Gam_inv_Gam (x : Hs d) : Gam (unit_inv hG) (Gam hG x) = x := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  refine mem_of_local (S := {v | Gam (unit_inv hG) (Gam hG v) = v})
    (isClosed_eq ((Gam (unit_inv hG)).continuous.comp (Gam hG).continuous) continuous_id)
    (fun a r Y => ?_) x
  show Gam (unit_inv hG) (Gam hG (emb a r Y)) = emb a r Y
  rw [Gam_emb, Gam_emb, conjTranspose_conjTranspose]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tp Gᴴ) (tp G), tp_mul, hG', tp_one, Matrix.one_mul, Matrix.mul_one]

theorem Gam_Gam_inv (x : Hs d) : Gam hG (Gam (unit_inv hG) x) = x := by
  refine mem_of_local (S := {v | Gam hG (Gam (unit_inv hG) v) = v})
    (isClosed_eq ((Gam hG).continuous.comp (Gam (unit_inv hG)).continuous) continuous_id)
    (fun a r Y => ?_) x
  show Gam hG (Gam (unit_inv hG) (emb a r Y)) = emb a r Y
  rw [Gam_emb, Gam_emb, conjTranspose_conjTranspose]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tp G) (tp Gᴴ), tp_mul, hG, tp_one, Matrix.one_mul, Matrix.mul_one]

theorem norm_Gam (x : Hs d) : ‖Gam hG x‖ = ‖x‖ := by
  refine le_antisymm (norm_Gam_le hG x) ?_
  calc ‖x‖ = ‖Gam (unit_inv hG) (Gam hG x)‖ := by rw [Gam_inv_Gam]
    _ ≤ ‖Gam hG x‖ := norm_Gam_le _ _

/-- **`Γ_g` is unitary**: a linear isometry equivalence with inverse `Γ_{g^*}`. -/
def GamE : Hs d ≃ₗᵢ[ℂ] Hs d :=
  { toFun := Gam hG
    invFun := Gam (unit_inv hG)
    map_add' := fun x y => (Gam hG).map_add x y
    map_smul' := fun c x => (Gam hG).map_smul c x
    left_inv := fun x => Gam_inv_Gam hG x
    right_inv := fun x => Gam_Gam_inv hG x
    norm_map' := norm_Gam hG }

lemma GamE_apply (x : Hs d) : GamE hG x = Gam hG x := rfl

theorem inner_Gam (x y : Hs d) : ⟪Gam hG x, Gam hG y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← GamE_apply, ← GamE_apply]; exact (GamE hG).inner_map_map x y

/-- `Γ_g 𝖲 = 𝖲 Γ_g`. -/
theorem Gam_Sh (n : ℤ) (x : Hs d) : Gam hG (Sh n x) = Sh n (Gam hG x) := by
  refine mem_of_local (S := {v | Gam hG (Sh n v) = Sh n (Gam hG v)})
    (isClosed_eq ((Gam hG).continuous.comp (Sh n).continuous)
      ((Sh n).continuous.comp (Gam hG).continuous)) (fun a r Y => ?_) x
  show Gam hG (Sh n (emb a r Y)) = Sh n (Gam hG (emb a r Y))
  rw [Sh_emb, Gam_emb, Gam_emb, Sh_emb]

/-- Two vectors with the same coefficients on all large symmetric intervals are equal. -/
lemma ext_of_toMat {x y : Hs d} (N0 : ℕ)
    (h : ∀ N : ℕ, N0 ≤ N → toMat (-(N : ℤ)) (2 * N + 1) x = toMat (-(N : ℤ)) (2 * N + 1) y) :
    x = y := by
  refine ext_coef fun w => ?_
  have hw := suppIn_bd w (le_max_right N0 (bd w))
  rw [← wd_rst hw, ← cf_toMat, ← cf_toMat, h _ (le_max_left _ _)]

/-- **`Γ_g T_{s,u} = T_{s,u} Γ_g`** (every rapidity `u`). -/
theorem Gam_Trow (s : ℕ) (u : ℝ) (x : Hs d) : Gam hG ((symGate s u).Trow x) = (symGate s u).Trow (Gam hG x) := by
  refine mem_of_local (S := {v | Gam hG ((symGate s u).Trow v) = (symGate s u).Trow (Gam hG v)})
    (isClosed_eq ((Gam hG).continuous.comp ((symGate s u).Trow).continuous)
      (((symGate s u).Trow).continuous.comp (Gam hG).continuous)) (fun a r Y => ?_) x
  show Gam hG ((symGate s u).Trow (emb a r Y)) = (symGate s u).Trow (Gam hG (emb a r Y))
  refine ext_of_toMat (a.natAbs + r) fun N hN => ?_
  have hx : emb a r Y ∈ HL (Set.Iic (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono (fun y hy => by
      simp only [Iv, Set.mem_setOf_eq] at hy; simp only [Set.mem_Iic]; push_cast; omega)
      (emb_mem a Y)
  rw [toMat_Gam, (symGate _ u).toMat_Trow hx, (symGate _ u).toMat_Trow (Gam_mem_HL hG hx), toMat_Gam, TcU_tp hG]

/-- **`Γ_g T_{s,u}^* = T_{s,u}^* Γ_g`** (every rapidity `u`). -/
theorem Gam_TrowA (s : ℕ) (u : ℝ) (x : Hs d) : Gam hG ((symGate s u).TrowA x) = (symGate s u).TrowA (Gam hG x) := by
  refine mem_of_local (S := {v | Gam hG ((symGate s u).TrowA v) = (symGate s u).TrowA (Gam hG v)})
    (isClosed_eq ((Gam hG).continuous.comp ((symGate s u).TrowA).continuous)
      (((symGate s u).TrowA).continuous.comp (Gam hG).continuous)) (fun a r Y => ?_) x
  show Gam hG ((symGate s u).TrowA (emb a r Y)) = (symGate s u).TrowA (Gam hG (emb a r Y))
  refine ext_of_toMat (a.natAbs + r) fun N hN => ?_
  have hx : emb a r Y ∈ HL (Set.Ici (-(N : ℤ))) :=
    HL_mono (fun y hy => by
      simp only [Iv, Set.mem_setOf_eq] at hy; simp only [Set.mem_Ici]; omega) (emb_mem a Y)
  rw [toMat_Gam, (symGate _ u).toMat_TrowA hx, (symGate _ u).toMat_TrowA (Gam_mem_HL hG hx), toMat_Gam, TcA_tp hG]

theorem Gam_Trow_pow (s : ℕ) (u : ℝ) (x : Hs d) :
    ∀ n : ℕ, Gam hG (((symGate s u).Trow ^ n) x) = ((symGate s u).Trow ^ n) (Gam hG x)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Gam_Trow,
      Gam_Trow_pow s u x n]

theorem Gam_TrowA_pow (s : ℕ) (u : ℝ) (x : Hs d) :
    ∀ n : ℕ, Gam hG (((symGate s u).TrowA ^ n) x) = ((symGate s u).TrowA ^ n) (Gam hG x)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Gam_TrowA,
      Gam_TrowA_pow s u x n]

/-- The row moments are `Γ_g`-invariant: `⟨Γ_g x, T^n Γ_g y⟩ = ⟨x, T^n y⟩`. -/
theorem inner_Trow_pow_Gam (s : ℕ) (u : ℝ) (n : ℕ) (x y : Hs d) :
    ⟪Gam hG x, ((symGate s u).Trow ^ n) (Gam hG y)⟫_ℂ = ⟪x, ((symGate s u).Trow ^ n) y⟫_ℂ := by
  rw [← Gam_Trow_pow, inner_Gam]

/-! ### Charges and currents -/

include hG in
lemma chi_conj (q : Matrix (Fin d) (Fin d) ℂ) : chi (G * q * Gᴴ) = chi q := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  have e : trace (G * q * Gᴴ * (G * q * Gᴴ)) = trace (q * q) := by
    calc trace (G * q * Gᴴ * (G * q * Gᴴ)) = trace (G * (q * q) * Gᴴ) := by
          congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᴴ G, hG', Matrix.one_mul]
      _ = trace (q * q) := by rw [trace_mul_comm, ← Matrix.mul_assoc, hG', Matrix.one_mul]
  unfold chi; rw [e]

/-- `Γ_g q_x(q) = q_x(gqg^*)`. -/
theorem Gam_qv (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) : Gam hG (qv q x) = qv (G * q * Gᴴ) x := by
  unfold qv; rw [Gam_emb, conj_tp_loc hG]

/-- `Γ_g j_x(q) = j_x(gqg^*)`. -/
theorem Gam_jv (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) : Gam hG (jv q x) = jv (G * q * Gᴴ) x := by
  unfold jv; rw [Gam_emb, conj_tp_jcur hG]

theorem Gam_xv (q : Matrix (Fin d) (Fin d) ℂ) : Gam hG (xv q) = xv (G * q * Gᴴ) := by
  unfold xv xcur; rw [Gam_emb, Matrix.mul_smul, Matrix.smul_mul, conj_tp_jcur hG, chi_conj hG]

theorem Gam_ev (q : Matrix (Fin d) (Fin d) ℂ) : Gam hG (ev q) = ev (G * q * Gᴴ) := by
  unfold ev; rw [map_smul, Gam_qv, chi_conj hG]

include hG in
/-- **The WLOG "`q` real diagonal"**: the moments `⟨𝗑, T^n 𝖲^m 𝗑⟩` (and every other
`⟨y, T^n 𝖲^m y'⟩` built from `𝗑, e, q_x, j_x`) are the same for `q` and `gqg^*`. -/
theorem inner_xv_Trow_pow_Sh_conj (q : Matrix (Fin d) (Fin d) ℂ) (s : ℕ) (u : ℝ) (n : ℕ)
    (m : ℤ) : ⟪xv (G * q * Gᴴ), ((symGate s u).Trow ^ n) (Sh m (xv (G * q * Gᴴ)))⟫_ℂ
      = ⟪xv q, ((symGate s u).Trow ^ n) (Sh m (xv q))⟫_ℂ := by
  rw [← Gam_xv hG, ← Gam_Sh, inner_Trow_pow_Gam]

end Gam

/-! ### Real diagonalization (Mathlib's spectral theorem) -/

/-- Every traceless Hermitian `q` has a unitary `g` with `gqg^*` real diagonal and traceless. -/
theorem exists_unitary_real_diag {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q)
    (hq : trace q = 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℂ, G * Gᴴ = 1 ∧ ∃ μ : Fin d → ℝ, ∑ i, μ i = 0 ∧
      G * q * Gᴴ = diagonal (fun i => (μ i : ℂ)) := by
  have hH : q.IsHermitian := hqH
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hGG : star U * (star U)ᴴ = 1 := by
    rw [← star_eq_conjTranspose, star_star]
    exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hD : star U * q * (star U)ᴴ = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    rw [← star_eq_conjTranspose, star_star]
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hH.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨star U, hGG, hH.eigenvalues, ?_, hD⟩
  have ht := congrArg trace hD
  rw [trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hGG, Matrix.one_mul, hq,
    trace_diagonal] at ht
  exact_mod_cast ht.symm

end Kpz.Setting
