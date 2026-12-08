import Kpz.Rows.Finite.EndSym

/-!
# lem:degree and lem:sector-chain on `End(Aux_t)`

Notation (all on `EA d t = End(Aux_t)`):

* `Vm a b = δ_ab - (2W_0)^{-1} K_ab`, the site components of the zero-rapidity gate conjugation
  `R^*(Y ⊗ 1)R = Σ_ab 𝒱_ab(Y) ⊗ e_ab` (lem:onesite(i)), where
  `K_ab Y = Σ_x (G_xa [G_bx, Y] - [G_xa, Y] G_bx)` (`Kg`);
* `SL a b = {G_ba, ·}` (the maps `S` of lem:degree in the basis `e_ab`);
* `pkl d t k l = λ_k(Π_l 𝒱) / d` (eq:pjl in the site basis `e_ab`: the factor `1/d` replaces the
  orthonormal letters `f_β`).

Results:

* lem:degree: `Pj_deg`, `deg_eq_iSup` (`𝒟_j = ⊕_{i ≤ j} ℋ_i`), `hw_mem_Hs` (`G_1d^j ∈ ℋ_j`, nonzero,
  highest weight by `hw_raise`), `adg_mem_Hs` (`J` preserves `ℋ_j`), `ip_acg` (`S` self-adjoint),
  `Pj_acg_tri` (`S ℋ_j ⊂ ℋ_{j-1} ⊕ ℋ_j ⊕ ℋ_{j+1}`).
* lem:sector-chain on `End(Aux_t)`: `law_V` (the law (i)), `pkl_tri`, `pkl_db` (ii),
  `pkl_lower` (iii).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Matrix Kpz.Lax

namespace Kpz.Rows.Finite

open Kpz.CurrentBound Kpz.Inputs

/-! ### Linear versions of `adg`, `acg`, `Kg` -/

section Lin

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)

/-- `Y ↦ [G_ab, Y]` as a linear map. -/
def adgL (a b : Fin d) : A →ₗ[ℂ] A := LinearMap.mulLeft ℂ (L.g a b) - LinearMap.mulRight ℂ (L.g a b)

lemma adgL_apply (a b : Fin d) (y : A) : adgL L a b y = adg L a b y := rfl

/-- `Y ↦ {G_ab, Y}` as a linear map. -/
def acgL (a b : Fin d) : A →ₗ[ℂ] A := LinearMap.mulLeft ℂ (L.g a b) + LinearMap.mulRight ℂ (L.g a b)

lemma acgL_apply (a b : Fin d) (y : A) : acgL L a b y = acg L a b y := rfl

/-- `K_ab` as a linear map. -/
def KgL (a b : Fin d) : A →ₗ[ℂ] A :=
  ∑ x, (LinearMap.mulLeft ℂ (L.g x a) ∘ₗ adgL L b x - LinearMap.mulRight ℂ (L.g b x) ∘ₗ adgL L x a)

lemma KgL_apply (a b : Fin d) (y : A) : KgL L a b y = Kg L a b y := by
  rw [Kg_eq, KgL, LinearMap.sum_apply]
  rfl

lemma adg_sub (a b : Fin d) (y y' : A) : adg L a b (y - y') = adg L a b y - adg L a b y' :=
  (adgL L a b).map_sub y y'

lemma adg_smul (a b : Fin d) (c : ℂ) (y : A) : adg L a b (c • y) = c • adg L a b y :=
  (adgL L a b).map_smul c y

lemma adg_zero (a b : Fin d) : adg L a b 0 = 0 := (adgL L a b).map_zero

lemma acg_smul (a b : Fin d) (c : ℂ) (y : A) : acg L a b (c • y) = c • acg L a b y :=
  (acgL L a b).map_smul c y

end Lin

variable {d t : ℕ}

/-! ### The site components of the gate -/

/-- `𝒱_ab = δ_ab - (2W_0)^{-1} K_ab`. -/
def Vm (a b : Fin d) : Module.End ℂ (EA d t) :=
  (if a = b then LinearMap.id else 0) - ((2 : ℂ) * ((W0 t : ℝ) : ℂ))⁻¹ • KgL (symRep d t) a b

lemma Vm_apply (a b : Fin d) (Y : EA d t) :
    Vm a b Y = (if a = b then Y else 0) - ((2 : ℂ) * ((W0 t : ℝ) : ℂ))⁻¹ • Kg (symRep d t) a b Y := by
  unfold Vm
  split_ifs <;> simp [KgL_apply]

/-- `S_ab = {G_ba, ·}`. -/
def SL (a b : Fin d) : Module.End ℂ (EA d t) := acgL (symRep d t) b a

lemma SL_apply (a b : Fin d) (Y : EA d t) : SL a b Y = acg (symRep d t) b a Y := rfl

/-- `Π_l 𝒱_ab`. -/
def FV (l : ℕ) (a b : Fin d) : Module.End ℂ (EA d t) := Pj d t l ∘ₗ Vm a b

/-- **eq:pjl** (site basis `e_ab`): `p_kl = λ_k(Π_l 𝒱)/d`. -/
def pkl (d t k l : ℕ) : ℝ := lamF (FV (d := d) (t := t) l) k / d

/-! ### Transformation laws -/

lemma IsLaw.sub {F G : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F) (hG : IsLaw G) :
    IsLaw (fun a b => F a b - G a b) := by
  intro a b c e Y
  simp only [LinearMap.sub_apply, hF a b c e Y, hG a b c e Y, adg_sub]
  split_ifs <;> abel

lemma IsLaw.smul (c0 : ℂ) {F : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F) :
    IsLaw (fun a b => c0 • F a b) := by
  intro a b c e Y
  simp only [LinearMap.smul_apply, hF a b c e Y, adg_smul]
  split_ifs <;> simp [smul_add, smul_sub]

lemma IsLaw.comp {F : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F)
    (φ : Module.End ℂ (EA d t))
    (hφ : ∀ (c e : Fin d) (Y : EA d t), φ (adg (symRep d t) c e Y) = adg (symRep d t) c e (φ Y)) :
    IsLaw (fun a b => φ ∘ₗ F a b) := by
  intro a b c e Y
  simp only [LinearMap.comp_apply, hF a b c e Y, map_add, map_sub, hφ]
  split_ifs <;> simp

lemma isLaw_D : IsLaw (fun a b : Fin d =>
    (if a = b then LinearMap.id else 0 : Module.End ℂ (EA d t))) := by
  intro a b c e Y
  have h : ∀ (p : Prop) [Decidable p] (Z : EA d t),
      (if p then LinearMap.id else (0 : Module.End ℂ (EA d t))) Z = if p then Z else 0 := by
    intro p _ Z; split_ifs <;> rfl
  simp only [h]
  split_ifs <;> subst_vars <;> simp_all [adg_zero]

lemma isLaw_K : IsLaw (fun a b : Fin d => KgL (symRep d t) a b) := by
  intro a b c e Y
  simp only [KgL_apply]
  exact Kg_law _ a b c e Y

lemma isLaw_Vm : IsLaw (fun a b => Vm (d := d) (t := t) a b) :=
  isLaw_D.sub (isLaw_K.smul _)

lemma isLaw_S : IsLaw (fun a b => SL (d := d) (t := t) a b) := by
  intro a b c e Y
  simp only [SL_apply]
  exact acg_law _ a b c e Y

lemma Pj_adg (hd : 2 ≤ d) (l : ℕ) (c e : Fin d) (Y : EA d t) :
    Pj d t l (adg (symRep d t) c e Y) = adg (symRep d t) c e (Pj d t l Y) :=
  Pj_comm (by omega) (adgL (symRep d t) c e) (fun Y => cas_adg _ c e Y) l Y

lemma Pj_cas (hd : 2 ≤ d) (l : ℕ) (Y : EA d t) :
    Pj d t l ((symRep d t).cas Y) = cj d l • Pj d t l Y := by
  have h := Pj_comm (by omega) (casA d t) (fun Y => rfl) l Y
  rw [casA_apply, casA_apply] at h
  rw [h]
  exact mem_Hs.mp (Pj_mem (by omega) l Y)

lemma isLaw_FV (hd : 2 ≤ d) (l : ℕ) : IsLaw (FV (d := d) (t := t) l) :=
  isLaw_Vm.comp (Pj d t l) (Pj_adg (by omega) l)

lemma isLaw_PS (hd : 2 ≤ d) (l : ℕ) :
    IsLaw (fun a b => Pj d t l ∘ₗ SL (d := d) (t := t) a b) :=
  isLaw_S.comp (Pj d t l) (Pj_adg (by omega) l)

/-! ### The multipliers `(d + c_k - c_l)/(4W_0)` -/

/-- `c_j = j(j+d-1)` as a real number. -/
def cjR (d j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + d - 1)

lemma cj_eq (hd : 1 ≤ d) (j : ℕ) : cj d j = ((cjR d j : ℝ) : ℂ) := by
  unfold cj cjR GlRel.cD
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast; ring

/-- `μ_kl = (d + c_k - c_l)/(4W_0)`. -/
def mu (d t k l : ℕ) : ℝ := ((d : ℝ) + cjR d k - cjR d l) / (4 * W0 t)

/-- Proof of lem:sector-chain(ii): `Π_l 𝒱_ab Y = μ_kl Π_l S_ab Y` for `Y ∈ ℋ_k`, `l ≠ k`. -/
lemma Pj_Vm_Hs (hd : 2 ≤ d) {k l : ℕ} (hk : k ≤ t) (hkl : l ≠ k) {Y : EA d t}
    (hY : Y ∈ Hs d t k) (a b : Fin d) :
    Pj d t l (Vm a b Y) = ((mu d t k l : ℝ) : ℂ) • Pj d t l (SL a b Y) := by
  have hPY : Pj d t l Y = 0 := by rw [Pj_Hs (by omega) hk hY, if_neg (fun h => hkl h.symm)]
  have hcasY : (symRep d t).cas Y = cj d k • Y := mem_Hs.mp hY
  have hS := cas_acg (symRep d t) b a Y
  have h2 := two_Kg (symRep d t) a b Y
  have hA : Pj d t l (∑ x, (acg (symRep d t) x a (adg (symRep d t) b x Y)
        - acg (symRep d t) b x (adg (symRep d t) x a Y)))
      = (cj d l - cj d k - d) • Pj d t l (acg (symRep d t) b a Y) := by
    have e : ∑ x, (acg (symRep d t) x a (adg (symRep d t) b x Y)
          - acg (symRep d t) b x (adg (symRep d t) x a Y))
        = ((symRep d t).cas (acg (symRep d t) b a Y) - acg (symRep d t) b a ((symRep d t).cas Y))
          - (d : ℂ) • acg (symRep d t) b a Y + (if b = a then (2 * (t : ℂ)) • Y else 0) := by
      rw [hS]; abel
    have h0 : Pj d t l (if b = a then (2 * (t : ℂ)) • Y else 0) = 0 := by
      split_ifs <;> simp [hPY]
    rw [e, map_add, map_sub, map_sub, Pj_cas (by omega), hcasY, acg_smul, map_smul, map_smul, h0,
      add_zero, sub_smul, sub_smul]
  have hB : Pj d t l (∑ x, (adg (symRep d t) x a (adg (symRep d t) b x Y)
      + adg (symRep d t) b x (adg (symRep d t) x a Y))) = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun x _ => ?_
    rw [map_add, Pj_adg (by omega), Pj_adg (by omega), Pj_adg (by omega), Pj_adg (by omega), hPY, adg_zero, adg_zero,
      adg_zero, add_zero]
  have hK : Pj d t l (Kg (symRep d t) a b Y)
      = (2 : ℂ)⁻¹ • ((cj d l - cj d k - d) • Pj d t l (acg (symRep d t) b a Y)) := by
    rw [← hA, ← add_zero (Pj d t l (∑ x, _)), ← hB, ← map_add, ← h2, map_smul, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h0 : Pj d t l (if a = b then Y else 0) = 0 := by split_ifs <;> simp [hPY]
  rw [Vm_apply, map_sub, map_smul, h0, zero_sub, hK, SL_apply, smul_smul, smul_smul, ← neg_smul]
  congr 1
  have hW : ((W0 t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (W0_pos t).ne'
  rw [cj_eq (by omega), cj_eq (by omega), mu]
  push_cast
  field_simp <;> ring

/-! ### lem:degree -/

lemma cj_zero : cj d 0 = 0 := by simp [cj, GlRel.cD]

/-- `𝒟_j ⊂ ⊕_{i ≤ j} ℋ_i`. -/
lemma Pj_deg [NeZero d] (hd : 2 ≤ d) :
    ∀ (j : ℕ) {Y : EA d t}, Y ∈ (symRep d t).deg j → ∀ k, j < k → Pj d t k Y = 0
  | 0, Y, hY, k, hk => by
      have h := Pj_cas (by omega) k Y
      rw [GlRel.cas_deg_zero hY, map_zero] at h
      have hc : cj d k ≠ 0 := cj_zero (d := d) ▸ cj_ne (by omega) (show k ≠ 0 by omega)
      exact (smul_eq_zero.mp h.symm).resolve_left hc
  | j + 1, Y, hY, k, hk => by
      have h0 := Pj_deg (by omega) j (GlRel.cas_deg_succ j hY) k (by omega)
      rw [map_sub, Pj_cas (by omega), map_smul] at h0
      have : (cj d k - cj d (j + 1)) • Pj d t k Y = 0 := by rw [sub_smul]; exact h0
      exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (cj_ne (by omega) (by omega)))

/-- `ℋ_j ⊂ 𝒟_j`. -/
lemma Hs_le_deg (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) :
    Hs d t j ≤ (symRep d t).deg j := by
  have hW := (Kpz.Inputs.endSym hd t).irred j hj (Hs d t j ⊓ (symRep d t).deg j) inf_le_left
    (fun a b Y hY => Submodule.mem_inf.mpr ⟨adg_mem_Hs a b (Submodule.mem_inf.mp hY).1,
      GlRel.comm_mem_deg a b j (Submodule.mem_inf.mp hY).2⟩)
  rcases hW with h | h
  · exfalso
    have hm : (symRep d t).g (i1 hd) (iD hd) ^ j ∈ Hs d t j ⊓ (symRep d t).deg j :=
      Submodule.mem_inf.mpr ⟨hw_mem_Hs hd j, pow_mem_deg _ _ j⟩
    rw [h, Submodule.mem_bot] at hm
    exact hw_ne_zero hd hj hm
  · rw [← h]; exact inf_le_right

/-- **lem:degree**: `𝒟_j = ⊕_{i ≤ j} ℋ_i`. -/
theorem deg_eq_iSup (hd : 2 ≤ d) (j : ℕ) :
    (symRep d t).deg j = ⨆ i ∈ (range (t + 1)).filter (· ≤ j), Hs d t i := by
  haveI : NeZero d := ⟨by omega⟩
  apply le_antisymm
  · intro Y hY
    rw [← sum_Pj hd Y, ← sum_filter_add_sum_filter_not (range (t + 1)) (· ≤ j)]
    have h0 : ∑ k ∈ (range (t + 1)).filter (fun k => ¬ k ≤ j), Pj d t k Y = 0 :=
      sum_eq_zero fun k hk => Pj_deg hd j hY k (by simp only [mem_filter] at hk; omega)
    rw [h0, add_zero]
    exact Submodule.sum_mem _ fun k hk =>
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (Pj_mem hd k Y))
  · refine iSup₂_le fun i hi => ?_
    simp only [mem_filter, mem_range] at hi
    exact (Hs_le_deg hd (by omega)).trans (GlRel.deg_mono hi.2)

lemma acg_mem_deg {j : ℕ} {Y : EA d t} (hY : Y ∈ (symRep d t).deg j) (b a : Fin d) :
    acg (symRep d t) b a Y ∈ (symRep d t).deg (j + 1) := by
  have e : acg (symRep d t) b a Y = (2 : ℂ) • ((symRep d t).g b a * Y)
      - ((symRep d t).g b a * Y - Y * (symRep d t).g b a) := by
    unfold acg; rw [two_smul]; abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (GlRel.g_mul_mem b a hY))
    (GlRel.deg_le_succ j (GlRel.comm_mem_deg b a j hY))

/-- **lem:degree**: `S` maps `ℋ_j` into `ℋ_{j-1} ⊕ ℋ_j ⊕ ℋ_{j+1}`. -/
theorem Pj_acg_tri (hd : 2 ≤ d) {j l : ℕ} (hj : j ≤ t) {Y : EA d t}
    (hY : Y ∈ Hs d t j) (hjl : l + 2 ≤ j ∨ j + 2 ≤ l) (a b : Fin d) :
    Pj d t l (acg (symRep d t) b a Y) = 0 := by
  haveI : NeZero d := ⟨by omega⟩
  rcases hjl with h | h
  · apply ip_ext; intro X
    rw [ip_zero_right, ← ip_Pj hd, ← ip_acg]
    have hYY : Pj d t j Y = Y := by rw [Pj_Hs (by omega) hj hY, if_pos rfl]
    rw [← hYY, ← ip_Pj hd,
      Pj_deg hd (l + 1) (acg_mem_deg (Hs_le_deg hd (by omega) (Pj_mem hd l X)) a b) j
        (by omega), ip_zero_left]
  · exact Pj_deg hd (j + 1) (acg_mem_deg (Hs_le_deg hd hj hY) b a) l (by omega)

/-! ### The transition numbers `p_kl` -/

/-- `h_k = dim ℋ_k`. -/
def hR (d t k : ℕ) : ℝ := (Module.finrank ℂ (Hs d t k) : ℝ)

lemma hR_pos (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ t) : 0 < hR d t k := by
  unfold hR; exact_mod_cast dim_pos hd hk

lemma hsM_smul (c : ℂ) (φ : Module.End ℂ (EA d t)) : hsM (c • φ) = ‖c‖ ^ 2 * hsM φ := by
  unfold hsM; rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, hn_smul, mul_pow]

lemma hsM_eq_zero {φ : Module.End ℂ (EA d t)} (h : ∀ X, φ X = 0) : hsM φ = 0 := by
  unfold hsM; simp [h, hn]

lemma hsM_nonneg (φ : Module.End ℂ (EA d t)) : 0 ≤ hsM φ := by
  unfold hsM; exact sum_nonneg fun p _ => by positivity

/-- `σ_kl = Σ_ab ‖Π_l S_ab Π_k‖_HS^2`. -/
def sig (d t k l : ℕ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, hsM ((Pj d t l ∘ₗ SL (d := d) (t := t) a b) ∘ₗ Pj d t k)

lemma FV_Pj (hd : 2 ≤ d) {k l : ℕ} (hk : k ≤ t) (hkl : l ≠ k) (a b : Fin d) :
    FV l a b ∘ₗ Pj d t k = ((mu d t k l : ℝ) : ℂ) • ((Pj d t l ∘ₗ SL a b) ∘ₗ Pj d t k) := by
  apply LinearMap.ext; intro Y
  simp only [FV, LinearMap.comp_apply, LinearMap.smul_apply]
  exact Pj_Vm_Hs (by omega) hk hkl (Pj_mem (by omega) k Y) a b

/-- `p_kl = μ_kl^2 σ_kl / (d h_k)` for `l ≠ k`. -/
lemma pkl_eq (hd : 2 ≤ d) {k l : ℕ} (hk : k ≤ t) (hkl : l ≠ k) :
    pkl d t k l = mu d t k l ^ 2 * sig d t k l / (hR d t k * d) := by
  unfold pkl lamF sig hR
  simp_rw [FV_Pj (by omega) hk hkl, hsM_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum]
  rw [div_div]

/-- `S_ab^† = S_ba` gives `σ_kl = σ_lk`. -/
lemma sig_symm (hd : 2 ≤ d) (k l : ℕ) : sig d t k l = sig d t l k := by
  unfold sig
  have h : ∀ a b : Fin d, hsM ((Pj d t l ∘ₗ SL (d := d) (t := t) a b) ∘ₗ Pj d t k)
      = hsM ((Pj d t k ∘ₗ SL b a) ∘ₗ Pj d t l) := by
    intro a b
    apply hsM_adj
    intro X Y
    simp only [LinearMap.comp_apply, SL_apply]
    rw [ip_Pj (by omega), ip_acg, ← ip_Pj (by omega)]
  simp_rw [h]
  exact sum_comm

lemma sig_tri (hd : 2 ≤ d) {k l : ℕ} (hk : k ≤ t)
    (h : l + 2 ≤ k ∨ k + 2 ≤ l) : sig d t k l = 0 :=
  sum_eq_zero fun a _ => sum_eq_zero fun b _ => hsM_eq_zero fun X => by
    simp only [LinearMap.comp_apply, SL_apply]
    exact Pj_acg_tri hd hk (Pj_mem (by omega) k X) h a b

lemma pkl_nonneg (k l : ℕ) : 0 ≤ pkl d t k l := by
  unfold pkl lamF
  exact div_nonneg (div_nonneg (sum_nonneg fun a _ => sum_nonneg fun b _ => hsM_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma pkl_of_gt {k : ℕ} (hk : t < k) (l : ℕ) : pkl d t k l = 0 := by
  unfold pkl lamF
  rw [Pj_of_gt hk]
  have : hsM (0 : Module.End ℂ (EA d t)) = 0 := hsM_eq_zero fun X => rfl
  simp [this]

/-- **lem:sector-chain(ii)**, first part: `p_kl = 0` for `|k - l| ≥ 2`. -/
theorem pkl_tri (hd : 2 ≤ d) {k l : ℕ} (h : l + 2 ≤ k ∨ k + 2 ≤ l) :
    pkl d t k l = 0 := by
  by_cases hk : k ≤ t
  · rw [pkl_eq (by omega) hk (by omega), sig_tri hd hk h]; simp
  · exact pkl_of_gt (by omega) l

/-- **lem:sector-chain(ii)**, detailed balance: `h_j p_{j,j+1} (j+d)^2 = h_{j+1} p_{j+1,j} j^2`. -/
theorem pkl_db (hd : 2 ≤ d) {j : ℕ} (hj : j + 1 ≤ t) :
    hR d t j * pkl d t j (j + 1) * ((j : ℝ) + d) ^ 2
      = hR d t (j + 1) * pkl d t (j + 1) j * (j : ℝ) ^ 2 := by
  rw [pkl_eq hd (by omega) (by omega), pkl_eq hd hj (by omega), sig_symm hd (j + 1) j]
  have h1 := hR_pos hd (t := t) (k := j) (by omega)
  have h2 := hR_pos hd hj
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hW := (W0_pos t).ne'
  unfold mu cjR
  push_cast
  field_simp <;> ring

/-- **lem:sector-chain(i)** on `End(Aux_t)`: `Σ_ab ‖Π_l 𝒱_ab Y‖^2 = d Σ_k p_kl ‖Π_k Y‖^2`. -/
theorem law_V (hd : 2 ≤ d) (l : ℕ) (Y : EA d t) :
    ∑ a, ∑ b, hn (Pj d t l (Vm a b Y)) ^ 2
      = (d : ℝ) * ∑ k ∈ range (t + 1), pkl d t k l * hn (Pj d t k Y) ^ 2 := by
  have h := law_sum hd (isLaw_FV (by omega) l) Y
  simp only [FV, LinearMap.comp_apply] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold pkl FV
  field_simp

/-! ### lem:sector-chain(iii) -/

/-- `(d-1) h_j = (2j+d-1) C(j+d-2, d-2)^2` (from the dimension in ext:endsym). -/
lemma hR_closed (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) :
    ((d : ℝ) - 1) * hR d t j
      = (2 * (j : ℝ) + d - 1) * (((j + d - 2).choose (d - 2) : ℕ) : ℝ) ^ 2 := by
  have h := (Kpz.Inputs.endSym hd t).dim j hj
  have hB : (j + d - 2).choose (d - 1) * (d - 1) = (j + d - 2).choose (d - 2) * j := by
    have h := Nat.choose_succ_right_eq (j + d - 2) (d - 2)
    rw [show d - 2 + 1 = d - 1 by omega, show j + d - 2 - (d - 2) = j by omega] at h
    exact h
  rw [choose_pascal hd] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  have hB' := congrArg (fun n : ℕ => (n : ℝ)) hB
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul] at h' hB'
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hB'
  unfold hR
  linear_combination ((d : ℝ) - 1) * h' + 2 * (((j + d - 2).choose (d - 2) : ℕ) : ℝ) * hB'

/-- `C(j+d-3, d-2)(j+d-2) = C(j+d-2, d-2) j`. -/
lemma choose_step (hd : 2 ≤ d) {j : ℕ} (hj : 1 ≤ j) :
    (j + d - 3).choose (d - 2) * (j + d - 2) = (j + d - 2).choose (d - 2) * j := by
  have h := Nat.choose_mul_succ_eq (j + d - 3) (d - 2)
  rw [show j + d - 3 + 1 = j + d - 2 by omega, show j + d - 2 - (d - 2) = j by omega] at h
  exact h

/-- `h_j ≤ 3(d-1)^2 h_{j-1}`. -/
lemma hR_ratio (hd : 2 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    hR d t j ≤ 3 * ((d : ℝ) - 1) ^ 2 * hR d t (j - 1) := by
  have h1 := hR_closed hd hjt
  have h0 := hR_closed hd (t := t) (j := j - 1) (by omega)
  rw [show j - 1 + d - 2 = j + d - 3 by omega, Nat.cast_sub hj1, Nat.cast_one] at h0
  have hs := congrArg (fun n : ℕ => (n : ℝ)) (choose_step hd hj1)
  simp only [Nat.cast_mul] at hs
  rw [Nat.cast_sub (by omega : 2 ≤ j + d)] at hs
  push_cast at hs
  set E := (((j + d - 2).choose (d - 2) : ℕ) : ℝ)
  set E' := (((j + d - 3).choose (d - 2) : ℕ) : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hE0 : 0 ≤ E' := Nat.cast_nonneg _
  have hx : ((j : ℝ) + d - 2) ^ 2 ≤ (((d : ℝ) - 1) * j) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith); nlinarith
  have hy : 2 * (j : ℝ) + d - 1 ≤ 3 * (2 * (j : ℝ) + d - 3) := by linarith
  -- `(2j+d-1) E^2 j^2 ≤ 3 (d-1)^2 (2j+d-3) E'^2 j^2`
  have key : (2 * (j : ℝ) + d - 1) * E ^ 2 * (j : ℝ) ^ 2
      ≤ 3 * ((d : ℝ) - 1) ^ 2 * ((2 * ((j : ℝ) - 1) + d - 1) * E' ^ 2) * (j : ℝ) ^ 2 := by
    have e1 : (2 * (j : ℝ) + d - 1) * E ^ 2 * (j : ℝ) ^ 2
        = (2 * (j : ℝ) + d - 1) * E' ^ 2 * ((j : ℝ) + d - 2) ^ 2 := by
      linear_combination (-(2 * (j : ℝ) + d - 1) * (E * j + E' * ((j : ℝ) + d - 2))) * hs
    rw [e1]
    have e2 : 3 * ((d : ℝ) - 1) ^ 2 * ((2 * ((j : ℝ) - 1) + d - 1) * E' ^ 2) * (j : ℝ) ^ 2
        = (3 * (2 * (j : ℝ) + d - 3)) * E' ^ 2 * (((d : ℝ) - 1) * j) ^ 2 := by ring
    rw [e2]
    apply mul_le_mul (mul_le_mul_of_nonneg_right hy (by positivity)) hx (by positivity)
    have : (0 : ℝ) ≤ 3 * (2 * (j : ℝ) + d - 3) := by linarith
    positivity
  have hpos : 0 < ((d : ℝ) - 1) * (j : ℝ) ^ 2 := by
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  rw [← h1, ← h0] at key
  nlinarith

/-- `C(N+1, K+2)(K+2)(K+1) = C(N, K)(N+1)(N-K)`. -/
lemma choose_two_step (N K : ℕ) :
    (N + 1).choose (K + 2) * ((K + 2) * (K + 1)) = N.choose K * ((N + 1) * (N - K)) := by
  have h1 := Nat.add_one_mul_choose_eq N (K + 1)
  have h2 := Nat.choose_succ_right_eq N K
  calc (N + 1).choose (K + 2) * ((K + 2) * (K + 1))
      = ((N + 1).choose (K + 1 + 1) * (K + 1 + 1)) * (K + 1) := by ring
    _ = (N + 1) * N.choose (K + 1) * (K + 1) := by rw [← h1]
    _ = (N + 1) * (N.choose (K + 1) * (K + 1)) := by ring
    _ = (N + 1) * (N.choose K * (N - K)) := by rw [h2]
    _ = N.choose K * ((N + 1) * (N - K)) := by ring

/-- `‖G^j‖^2 (2j+d-1)(2j+d-2) = j^2 (t+j+d-1)(t-j+1) ‖G^{j-1}‖^2`. -/
lemma hw_ratio (hd : 2 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    hn ((symRep d t).g (i1 hd) (iD hd) ^ j) ^ 2
        * ((2 * (j : ℝ) + d - 1) * (2 * (j : ℝ) + d - 2))
      = (j : ℝ) ^ 2 * ((t : ℝ) + j + d - 1) * ((t : ℝ) - j + 1)
        * hn ((symRep d t).g (i1 hd) (iD hd) ^ (j - 1)) ^ 2 := by
  rw [hn_hw_sq hd hjt, hn_hw_sq hd (by omega : j - 1 ≤ t)]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = i + 1 + u := ⟨t - (i + 1), by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hc := choose_two_step (2 * i + u + e + 2) (2 * i + e + 1)
  rw [show 2 * i + u + e + 2 - (2 * i + e + 1) = u + 1 by omega] at hc
  rw [show i + 1 - 1 = i by omega,
    show i + 1 + u + (i + 1) + (e + 2) - 1 = 2 * i + u + e + 2 + 1 by omega,
    show 2 * (i + 1) + (e + 2) - 1 = 2 * i + e + 1 + 2 by omega,
    show i + 1 + u + i + (e + 2) - 1 = 2 * i + u + e + 2 by omega,
    show 2 * i + (e + 2) - 1 = 2 * i + e + 1 by omega]
  generalize (2 * i + u + e + 2 + 1).choose (2 * i + e + 1 + 2) = C1 at hc ⊢
  generalize (2 * i + u + e + 2).choose (2 * i + e + 1) = C0 at hc ⊢
  have hc' := congrArg (fun n : ℕ => (n : ℝ)) hc
  rw [Nat.factorial_succ]
  push_cast at hc' ⊢
  linear_combination ((i : ℝ) + 1) ^ 2 * (i.factorial : ℝ) ^ 2 * hc'

/-- **lem:sector-chain(iii)**: `p_{j,j-1} ≥ j^2 t (t-j+1) / (12 d (d-1)^2 W_0^2)`. -/
theorem pkl_lower (hd : 2 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) / (12 * d * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2)
      ≤ pkl d t j (j - 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdm : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hW := W0_pos t
  set G := (symRep d t).g (i1 hd) (iD hd) with hG
  set lam := lamF (fun a b => Pj d t j ∘ₗ SL (d := d) (t := t) a b) (j - 1) with hlam
  set A := hn (G ^ j) ^ 2 with hA
  set B := hn (G ^ (j - 1)) ^ 2 with hB
  have hBpos : 0 < B := hn_hw_pos hd (by omega)
  -- the law (i) at the highest weight vector `G^{j-1}`
  have hlaw := law_sum hd (isLaw_PS hd j) (G ^ (j - 1))
  have hrhs : ∑ k ∈ range (t + 1), lamF (fun a b => Pj d t j ∘ₗ SL (d := d) (t := t) a b) k
      * hn (Pj d t k (G ^ (j - 1))) ^ 2 = lam * B := by
    rw [sum_eq_single (j - 1)]
    · rw [Pj_Hs (by omega) (by omega) (hw_mem_Hs hd (j - 1)), if_pos rfl]
    · intro k _ hk
      rw [Pj_Hs (by omega) (by omega) (hw_mem_Hs hd (j - 1)), if_neg (Ne.symm hk)]
      simp [hn]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hlhs : 4 * A ≤ ∑ a, ∑ b, hn ((Pj d t j ∘ₗ SL (d := d) (t := t) a b) (G ^ (j - 1))) ^ 2 := by
    have e : (Pj d t j ∘ₗ SL (d := d) (t := t) (iD hd) (i1 hd)) (G ^ (j - 1)) = (2 : ℂ) • G ^ j := by
      simp only [LinearMap.comp_apply, SL_apply]
      rw [hG, acg_hw _ hd (j - 1), show j - 1 + 1 = j by omega, map_smul,
        Pj_Hs (by omega) hjt (hw_mem_Hs hd j), if_pos rfl]
    have h1 : hn ((Pj d t j ∘ₗ SL (d := d) (t := t) (iD hd) (i1 hd)) (G ^ (j - 1))) ^ 2 = 4 * A := by
      rw [e, hn_smul, mul_pow, hA]; norm_num
    rw [← h1]
    refine le_trans ?_ (single_le_sum (f := fun a => ∑ b, hn ((Pj d t j ∘ₗ SL (d := d) (t := t) a b)
      (G ^ (j - 1))) ^ 2) (fun a _ => sum_nonneg fun b _ => sq_nonneg _) (mem_univ (iD hd)))
    exact single_le_sum (f := fun b => hn ((Pj d t j ∘ₗ SL (d := d) (t := t) (iD hd) b)
      (G ^ (j - 1))) ^ 2) (fun b _ => sq_nonneg _) (mem_univ (i1 hd))
  have hlb : 4 * A ≤ lam * B := by rw [← hrhs, ← hlaw]; exact hlhs
  have hsig : sig d t j (j - 1) = hR d t (j - 1) * lam := by
    have := hR_pos hd (t := t) (k := j - 1) (by omega)
    rw [sig_symm hd, hlam]
    unfold lamF sig
    unfold hR at this ⊢
    field_simp
  have hP := pkl_eq hd hjt (show j - 1 ≠ j by omega)
  have hmu : mu d t j (j - 1) = ((j : ℝ) + d - 1) / (2 * W0 t) := by
    unfold mu cjR
    rw [Nat.cast_sub hj1]
    field_simp <;> ring
  have hrat := hR_ratio hd hj1 hjt
  have hwr := hw_ratio hd hj1 hjt
  -- `j^2 t (t-j+1) ≤ (j+d-1)^2 λ`
  have key1 : (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) ≤ ((j : ℝ) + d - 1) ^ 2 * lam := by
    set Q := (2 * (j : ℝ) + d - 1) * (2 * (j : ℝ) + d - 2) with hQdef
    have hQ : 0 < Q := by
      have h1 : (0 : ℝ) < 2 * (j : ℝ) + d - 1 := by linarith
      have h2 : (0 : ℝ) < 2 * (j : ℝ) + d - 2 := by linarith
      positivity
    have hQ4 : Q ≤ 4 * ((j : ℝ) + d - 1) ^ 2 := by
      rw [hQdef]; nlinarith
    have ht0 : (0 : ℝ) < (t : ℝ) - j + 1 := by linarith
    have hT : (t : ℝ) * Q ≤ ((t : ℝ) + j + d - 1) * (4 * ((j : ℝ) + d - 1) ^ 2) :=
      mul_le_mul (by linarith) hQ4 hQ.le (by linarith)
    have h0 : 0 ≤ (j : ℝ) ^ 2 * ((t : ℝ) - j + 1) * B := by positivity
    have hAQ : 4 * (A * Q) ≤ lam * B * Q := by
      have := mul_le_mul_of_nonneg_right hlb hQ.le
      calc 4 * (A * Q) = 4 * A * Q := by ring
        _ ≤ lam * B * Q := this
    have : (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) * (B * Q)
        ≤ ((j : ℝ) + d - 1) ^ 2 * lam * (B * Q) := by
      calc (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) * (B * Q)
          = (j : ℝ) ^ 2 * ((t : ℝ) - j + 1) * B * ((t : ℝ) * Q) := by ring
        _ ≤ (j : ℝ) ^ 2 * ((t : ℝ) - j + 1) * B
            * (((t : ℝ) + j + d - 1) * (4 * ((j : ℝ) + d - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hT h0
        _ = ((j : ℝ) + d - 1) ^ 2 * (4 * (A * Q)) := by rw [hwr]; ring
        _ ≤ ((j : ℝ) + d - 1) ^ 2 * (lam * B * Q) := mul_le_mul_of_nonneg_left hAQ (sq_nonneg _)
        _ = ((j : ℝ) + d - 1) ^ 2 * lam * (B * Q) := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  have hR0 := hR_pos hd (t := t) (k := j - 1) (by omega)
  have hRj := hR_pos hd hjt
  rw [hP, hsig, hmu]
  have hden1 : 0 < 12 * (d : ℝ) * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have e : (((j : ℝ) + d - 1) / (2 * W0 t)) ^ 2 * (hR d t (j - 1) * lam)
      * (12 * d * ((d : ℝ) - 1) ^ 2 * W0 t ^ 2)
      = 3 * d * ((d : ℝ) - 1) ^ 2 * hR d t (j - 1) * (((j : ℝ) + d - 1) ^ 2 * lam) := by
    field_simp <;> ring
  rw [e]
  have hX : 0 ≤ (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) := by
    have : (0 : ℝ) ≤ (t : ℝ) - j + 1 := by linarith
    positivity
  calc (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) * (hR d t j * d)
      ≤ (j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1) * (3 * ((d : ℝ) - 1) ^ 2 * hR d t (j - 1) * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat hd0.le) hX
    _ = 3 * d * ((d : ℝ) - 1) ^ 2 * hR d t (j - 1) * ((j : ℝ) ^ 2 * t * ((t : ℝ) - j + 1)) := by
        ring
    _ ≤ 3 * d * ((d : ℝ) - 1) ^ 2 * hR d t (j - 1) * (((j : ℝ) + d - 1) ^ 2 * lam) :=
        mul_le_mul_of_nonneg_left key1 (by positivity)

end Kpz.Rows.Finite
