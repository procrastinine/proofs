import Kpz.Setting.Gauge
import Kpz.Setting.Reality
import Kpz.Rows.Finite.Commute
import Kpz.Rows.Products

/-!
# Symmetries of `ℋ` that commute with the rows

Maps of `ℋ` that act on every local algebra `Alg_I` by a fixed map, commute with every `E_Λ`, and
commute with the rows `T`, `T^*` of a gate once the gate has the corresponding symmetry.  They
give the symmetric sets of lem:reality for a Lax family (`Kpz/LaxFamily/Reality.lean`).

* `WMap`: the antilinear maps `(σY)_w = c_w \overline{Y_{f(w)}}` for a support-preserving bijection
  `f` of the words and unimodular `c`.  Instances: `Cj` (entrywise conjugation in the standard
  basis, `toMat_Cj`) and `Adj` (the adjoint, `toMat_Adj`).
* The finite channels for a matrix `X` in place of the gate (`UgOf`, `TcOf`, `TaOf`):
  conjugation by `ρ ⊗ g^{⊗I}` (`Ug_conj`, `TcOf_conj`), a sign (`TcOf_neg`), entrywise
  conjugation (`TcOf_cj`) and adjoints (`TcOf_conjTranspose`).
* `Gate.TcU_tp_of`, `Gate.TcU_kap_of` (and `TcA`): covariance of the channels of a gate `R` with
  `(ρ ⊗ g)^* R (ρ ⊗ g) = R`, and reality for `(V ⊗ θ)^* R (V ⊗ θ) = -\bar R`.
* `comm_Trow_of`, `comm_TrowA_of`: a continuous map of `ℋ` preserving every `ℋ_Λ` and acting on
  every `Alg_I` by a map that commutes with the finite channel commutes with `T` (`T^*`).
  Instances: `Gate.Gam_Trow_of`, `Gate.Kap_Trow_of`, `Gate.Adj_Trow` (and `TrowA`).
* `SymSet hθ hg`: the closed real subspace of `Y` with `Y^* = Y`, `κ(Y) = -Y` and `Γ_{g_k}Y = Y`
  for all `k` (lem:reality); `rowStable_SymSet`: it is stable under the rows of a gate family whose
  gates have the two symmetries; `symSet_noOneSite`: if no nonzero one-site matrix has the three
  symmetries, its elements lie in `ℋ_0` and have no one-site part.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### Antilinear maps given on the words -/

/-- An antilinear map of `ℋ`, `(σY)_w = c_w \overline{Y_{f(w)}}`, for a bijection `f` of the words
that preserves supports and unimodular `c`. -/
structure WMap (d : ℕ) [NeZero d] where
  f : Word d ≃ Word d
  c : Word d → ℂ
  norm_c : ∀ w, ‖c w‖ = 1
  supp : ∀ (Λ : Set ℤ) (w : Word d), SuppIn Λ (f w) ↔ SuppIn Λ w

namespace WMap

variable (σ : WMap d)

lemma memℓp (Y : Hs d) : Memℓp (fun w => σ.c w * star ((Y : Word d → ℂ) (σ.f w))) 2 := by
  have hY := lp.memℓp Y
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hY ⊢
  have e : (fun w => ‖σ.c w * star ((Y : Word d → ℂ) (σ.f w))‖ ^ (2 : ENNReal).toReal)
      = (fun w => ‖(Y : Word d → ℂ) w‖ ^ (2 : ENNReal).toReal) ∘ σ.f := by
    funext w; simp [σ.norm_c]
  rw [e]; exact σ.f.summable_iff.2 hY

/-- The map on `ℋ`. -/
def app (Y : Hs d) : Hs d := ⟨fun w => σ.c w * star ((Y : Word d → ℂ) (σ.f w)), σ.memℓp Y⟩

lemma app_apply (Y : Hs d) (w : Word d) :
    (σ.app Y : Word d → ℂ) w = σ.c w * star ((Y : Word d → ℂ) (σ.f w)) := rfl

lemma app_add (Y Y' : Hs d) : σ.app (Y + Y') = σ.app Y + σ.app Y' :=
  ext_coef fun w => by simp only [app_apply, lp.coeFn_add, Pi.add_apply, star_add, mul_add]

lemma app_sub (Y Y' : Hs d) : σ.app (Y - Y') = σ.app Y - σ.app Y' :=
  ext_coef fun w => by simp only [app_apply, lp.coeFn_sub, Pi.sub_apply, star_sub, mul_sub]

lemma app_neg (Y : Hs d) : σ.app (-Y) = -σ.app Y :=
  ext_coef fun w => by simp only [app_apply, lp.coeFn_neg, Pi.neg_apply, star_neg, mul_neg]

lemma app_real_smul (t : ℝ) (Y : Hs d) : σ.app ((t : ℂ) • Y) = (t : ℂ) • σ.app Y :=
  ext_coef fun w => by
    simp only [app_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    ring

lemma app_sum {ι : Type*} (t : Finset ι) (f : ι → Hs d) :
    σ.app (∑ i ∈ t, f i) = ∑ i ∈ t, σ.app (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ext_coef fun w => by simp [app_apply]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, app_add, ih]

lemma norm_app (Y : Hs d) : ‖σ.app Y‖ = ‖Y‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
  congr 1
  rw [← σ.f.tsum_eq (fun w => ‖(Y : Word d → ℂ) w‖ ^ (2 : ENNReal).toReal)]
  refine tsum_congr fun w => ?_
  simp [app_apply, σ.norm_c]

lemma continuous_app : Continuous σ.app :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun Y Y' => by
    rw [dist_eq_norm, dist_eq_norm, ← app_sub, norm_app]; simp).continuous

lemma EL_app (Λ : Set ℤ) (Y : Hs d) : EL Λ (σ.app Y) = σ.app (EL Λ Y) := by
  classical
  refine ext_coef fun w => ?_
  simp only [EL, cproj_apply, app_apply]
  by_cases h : SuppIn Λ w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((σ.supp Λ w).2 h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((σ.supp Λ w).1 h'))]; simp

lemma app_mem_HL {Λ : Set ℤ} {Y : Hs d} (hY : Y ∈ HL Λ) : σ.app Y ∈ HL Λ :=
  mem_HL.2 fun w hw => by
    rw [app_apply, hY _ (fun h => hw ((σ.supp Λ w).1 h)), star_zero, mul_zero]

lemma app_emb {r : ℕ} {φ : Matrix (Cfg d r) (Cfg d r) ℂ → Matrix (Cfg d r) (Cfg d r) ℂ}
    (h : ∀ (a : ℤ) (Y : Hs d), toMat a r (σ.app Y) = φ (toMat a r Y)) (a : ℤ)
    (M : Matrix (Cfg d r) (Cfg d r) ℂ) : σ.app (emb a r M) = emb a r (φ M) := by
  rw [← emb_eq_of_mem (σ.app_mem_HL (emb_mem a M)), h, toMat_emb]

end WMap

lemma lbar_lbar (a : Lt d) : lbar (lbar a) = a := by
  unfold lbar; rw [neg_neg]

lemma wbar_wbar (w : Word d) : wbar (wbar w) = w :=
  Finsupp.ext fun x => by simp only [wbar, Finsupp.mapRange_apply, lbar_lbar]

/-- `w ↦ w̄` as a bijection. -/
def wbarE : Word d ≃ Word d := ⟨wbar, wbar, wbar_wbar, wbar_wbar⟩

variable (d) in
/-- Entrywise complex conjugation (in the standard basis of every site), on `ℋ`. -/
def Cj : WMap d where
  f := wbarE
  c := fun _ => 1
  norm_c := fun _ => norm_one
  supp := fun _ _ => suppIn_wbar

lemma toMat_Cj (a : ℤ) (r : ℕ) (Y : Hs d) : toMat a r ((Cj d).app Y) = cj (toMat a r Y) :=
  ext_cf fun v => by
    rw [cf_toMat, WMap.app_apply, cf_cj, cf_toMat]
    show 1 * star ((Y : Word d → ℂ) (wbar (wd a v))) = _
    rw [one_mul, show wbar (wd a v) = wd a (lbar ∘ v) from (wd_comp _ lbar_zero a v).symm]

variable (d) in
/-- The adjoint `Y ↦ Y^*`, on `ℋ`. -/
def Adj : WMap d where
  f := wadjE
  c := fun w => om d ^ hc w
  norm_c := fun w => by rw [norm_pow, norm_om, one_pow]
  supp := fun _ _ => suppIn_wadj

lemma toMat_Adj (a : ℤ) (r : ℕ) (Y : Hs d) : toMat a r ((Adj d).app Y) = (toMat a r Y)ᴴ :=
  ext_cf fun v => by
    rw [cf_toMat, WMap.app_apply, cf_conjTranspose, cf_toMat]
    show om d ^ hc (wd a v) * star ((Y : Word d → ℂ) (wadj (wd a v))) = _
    unfold hc
    rw [sum_wd _ hcL_zero, show wadj (wd a v) = wd a (ladj ∘ v) from (wd_comp _ ladj_zero a v).symm]

/-! ### The finite channels of a matrix -/

section Channel

variable {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}

/-- `U_I = R_{r-1} ⋯ R_0` for a matrix `X` in place of the gate. -/
def UgOf (X : Matrix (α × Fin d) (α × Fin d) ℂ) : Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
  ((lI r).map fun j => thA j X).prod

/-- The finite channel `τ_A(U_I^*(1 ⊗ Y)U_I)` of a matrix `X`. -/
def TcOf (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA ((UgOf X)ᴴ * siteHom α (Cfg d r) Y * UgOf X)

/-- The adjoint finite channel `τ_A(U_I(1 ⊗ Y)U_I^*)` of a matrix `X`. -/
def TaOf (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA (UgOf X * siteHom α (Cfg d r) Y * (UgOf X)ᴴ)

lemma Gate.TcU_eq_TcOf (G : Gate α d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcU Y = TcOf G.R Y := rfl

lemma Gate.TcA_eq_TaOf (G : Gate α d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcA Y = TaOf G.R Y := rfl

lemma tp_split (g : Matrix (Fin d) (Fin d) ℂ) (j : Fin r) :
    (tp g : Matrix (Cfg d r) (Cfg d r) ℂ) = loc j g * tpv (Function.update (fun _ => g) j 1) := by
  rw [← tpv_update_one, tpv_mul]; unfold tp
  congr 1; funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma tpv_upd_comm_loc (g : Matrix (Fin d) (Fin d) ℂ) (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    tpv (Function.update (fun _ => g) j 1) * loc j o
      = loc j o * tpv (Function.update (fun _ => g) j 1) := by
  rw [← tpv_update_one, tpv_mul, tpv_mul]
  congr 1; funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma kron_tp_split (ρ : Matrix α α ℂ) (g : Matrix (Fin d) (Fin d) ℂ) (j : Fin r) :
    ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)
      = thA j (ρ ⊗ₖ g) * siteHom α (Cfg d r) (tpv (Function.update (fun _ => g) j 1)) := by
  have e : ρ ⊗ₖ g = auxHom α (Fin d) ρ * siteHom α (Fin d) g := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, map_mul, thA_aux, thA_site, Matrix.mul_assoc, ← map_mul, ← tp_split, auxHom_apply,
    siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Conjugating a gate at site `j` by `ρ ⊗ g^{⊗I}` conjugates it by `ρ ⊗ g`. -/
lemma thA_conj {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) (ρ : Matrix α α ℂ) (j : Fin r)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) * thA j X
        * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ
      = thA j ((ρ ⊗ₖ g) * X * (ρ ⊗ₖ g)ᴴ) := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Cfg d r) (Cfg d r) ℂ,
      Y = tpv (Function.update (fun _ => g) j 1) := ⟨_, rfl⟩
  have hc : siteHom α (Cfg d r) Y * thA j X = thA j X * siteHom α (Cfg d r) Y :=
    (commute_siteHom_thA (fun a b => by rw [hY]; exact tpv_upd_comm_loc g j _) X).eq
  have hYY : Y * Yᴴ = 1 := by
    rw [hY, tpv_conjTranspose, tpv_mul, ← tpv_one (d := d) (m := r)]
    congr 1; funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h, hg]
  rw [kron_tp_split ρ g j, ← hY, conjTranspose_mul, conjTranspose_siteHom, ← thA_conjTranspose]
  calc thA j (ρ ⊗ₖ g) * siteHom α (Cfg d r) Y * thA j X
        * (siteHom α (Cfg d r) Yᴴ * thA j (ρ ⊗ₖ g)ᴴ)
      = thA j (ρ ⊗ₖ g) * (siteHom α (Cfg d r) Y * thA j X) * siteHom α (Cfg d r) Yᴴ
          * thA j (ρ ⊗ₖ g)ᴴ := by simp only [Matrix.mul_assoc]
    _ = thA j (ρ ⊗ₖ g) * thA j X * (siteHom α (Cfg d r) Y * siteHom α (Cfg d r) Yᴴ)
          * thA j (ρ ⊗ₖ g)ᴴ := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← map_mul (siteHom α (Cfg d r)) Y Yᴴ, hYY, map_one, Matrix.mul_one, ← map_mul, ← map_mul]

lemma kron_unitary {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) : (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))
      * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ = 1 := by
  rw [conjTranspose_kron, ← mul_kronecker_mul, hρ, tp_unitary hg, one_kronecker_one]

lemma kron_unitary' {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) : (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ
      * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) = 1 :=
  mul_eq_one_comm.mp (kron_unitary hρ hg)

/-- Conjugating `U_I` by `ρ ⊗ g^{⊗I}` conjugates the gate by `ρ ⊗ g`. -/
lemma Ug_conj {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) * UgOf X
        * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ
      = UgOf ((ρ ⊗ₖ g) * X * (ρ ⊗ₖ g)ᴴ) := by
  have hK := kron_unitary (r := r) hρ hg
  have hK' := kron_unitary' (r := r) hρ hg
  unfold UgOf
  induction (lI r) with
  | nil => simp [hK]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← thA_conj hg, ← ih]
    set K := ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)
    calc K * (thA j X * (l.map fun j => thA j X).prod) * Kᴴ
        = K * thA j X * (Kᴴ * K) * (l.map fun j => thA j X).prod * Kᴴ := by
          rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma ptrA_kron_conj {ρ : Matrix α α ℂ} (hρ : ρᴴ * ρ = 1) (g : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    ptrA ((ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) * M
        * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ)
      = tp g * ptrA M * tp gᴴ := by
  have e : ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)
      = auxHom α (Cfg d r) ρ * siteHom α (Cfg d r) (tp g) := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, conjTranspose_mul, conjTranspose_auxHom, conjTranspose_siteHom, tp_conjTranspose]
  have e2 : auxHom α (Cfg d r) ρ * siteHom α (Cfg d r) (tp g) * M
        * (siteHom α (Cfg d r) (tp gᴴ) * auxHom α (Cfg d r) ρᴴ)
      = auxHom α (Cfg d r) ρ
        * (siteHom α (Cfg d r) (tp g) * M * siteHom α (Cfg d r) (tp gᴴ) * auxHom α (Cfg d r) ρᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [e2, Kpz.Rows.Finite.ptrA_aux_mul, Matrix.mul_assoc _ (auxHom α (Cfg d r) ρᴴ), ← map_mul, hρ, map_one,
    Matrix.mul_one, Kpz.Rows.Finite.ptrA_mul_siteHom, Kpz.Rows.Finite.ptrA_siteHom_mul]

lemma kron_site_conj {ρ : Matrix α α ℂ} (hρ : ρ * ρᴴ = 1) (g : Matrix (Fin d) (Fin d) ℂ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ)) * siteHom α (Cfg d r) Y
        * (ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ
      = siteHom α (Cfg d r) (tp g * Y * tp gᴴ) := by
  rw [siteHom_apply, siteHom_apply, conjTranspose_kron, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, hρ, tp_conjTranspose]

/-- Covariance of the finite channel: `𝒯_X(gYg^*) = g 𝒯_{X'}(Y) g^*`, `X' = (ρ⊗g)^* X (ρ⊗g)`. -/
lemma TcOf_conj {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TcOf X (tp g * Y * tp gᴴ) = tp g * TcOf ((ρ ⊗ₖ g)ᴴ * X * (ρ ⊗ₖ g)) Y * tp gᴴ := by
  have hK1 : (ρ ⊗ₖ g) * (ρ ⊗ₖ g)ᴴ = 1 := by
    rw [conjTranspose_kron, ← mul_kronecker_mul, hρ, hg, one_kronecker_one]
  have hρ' : ρᴴ * ρ = 1 := mul_eq_one_comm.mp hρ
  obtain ⟨X', hX'⟩ : ∃ X', X' = (ρ ⊗ₖ g)ᴴ * X * (ρ ⊗ₖ g) := ⟨_, rfl⟩
  have hX : X = (ρ ⊗ₖ g) * X' * (ρ ⊗ₖ g)ᴴ := by
    rw [hX', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hK1, Matrix.one_mul, Matrix.mul_assoc, hK1,
      Matrix.mul_one]
  rw [← hX']
  obtain ⟨K, hK⟩ : ∃ K : Matrix (α × Cfg d r) (α × Cfg d r) ℂ,
      K = ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ) := ⟨_, rfl⟩
  have hU : (UgOf X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) = K * UgOf X' * Kᴴ := by
    rw [hK, Ug_conj hρ hg, ← hX]
  have hS : siteHom α (Cfg d r) (tp g * Y * tp gᴴ) = K * siteHom α (Cfg d r) Y * Kᴴ := by
    rw [hK, kron_site_conj hρ g Y]
  have hKK : ∀ Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ, Kᴴ * (K * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hK, kron_unitary' hρ hg, Matrix.one_mul]
  unfold TcOf
  rw [hU, hS]
  have e : (K * UgOf X' * Kᴴ)ᴴ * (K * siteHom α (Cfg d r) Y * Kᴴ) * (K * UgOf X' * Kᴴ)
      = K * ((UgOf X')ᴴ * siteHom α (Cfg d r) Y * UgOf X') * Kᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, hKK]
  rw [e, hK, ptrA_kron_conj hρ' g]

lemma TaOf_conj {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TaOf X (tp g * Y * tp gᴴ) = tp g * TaOf ((ρ ⊗ₖ g)ᴴ * X * (ρ ⊗ₖ g)) Y * tp gᴴ := by
  have hK1 : (ρ ⊗ₖ g) * (ρ ⊗ₖ g)ᴴ = 1 := by
    rw [conjTranspose_kron, ← mul_kronecker_mul, hρ, hg, one_kronecker_one]
  have hρ' : ρᴴ * ρ = 1 := mul_eq_one_comm.mp hρ
  obtain ⟨X', hX'⟩ : ∃ X', X' = (ρ ⊗ₖ g)ᴴ * X * (ρ ⊗ₖ g) := ⟨_, rfl⟩
  have hX : X = (ρ ⊗ₖ g) * X' * (ρ ⊗ₖ g)ᴴ := by
    rw [hX', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hK1, Matrix.one_mul, Matrix.mul_assoc, hK1,
      Matrix.mul_one]
  rw [← hX']
  obtain ⟨K, hK⟩ : ∃ K : Matrix (α × Cfg d r) (α × Cfg d r) ℂ,
      K = ρ ⊗ₖ (tp g : Matrix (Cfg d r) (Cfg d r) ℂ) := ⟨_, rfl⟩
  have hU : (UgOf X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) = K * UgOf X' * Kᴴ := by
    rw [hK, Ug_conj hρ hg, ← hX]
  have hS : siteHom α (Cfg d r) (tp g * Y * tp gᴴ) = K * siteHom α (Cfg d r) Y * Kᴴ := by
    rw [hK, kron_site_conj hρ g Y]
  have hKK : ∀ Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ, Kᴴ * (K * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hK, kron_unitary' hρ hg, Matrix.one_mul]
  unfold TaOf
  rw [hU, hS]
  have e : (K * UgOf X' * Kᴴ) * (K * siteHom α (Cfg d r) Y * Kᴴ) * (K * UgOf X' * Kᴴ)ᴴ
      = K * (UgOf X' * siteHom α (Cfg d r) Y * (UgOf X')ᴴ) * Kᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, hKK]
  rw [e, hK, ptrA_kron_conj hρ' g]

lemma UgOf_neg_list (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ∀ l : List (Fin r), (l.map fun j => thA j (-X)).prod
      = ((-1 : ℂ) ^ l.length) • (l.map fun j => thA j X).prod
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, UgOf_neg_list X l, map_neg,
      List.length_cons, pow_succ, Matrix.mul_smul, Matrix.neg_mul, smul_neg, ← neg_smul, mul_neg_one]

lemma TcOf_neg (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TcOf (-X) Y = TcOf X Y := by
  have h : (-1 : ℂ) ^ (lI r).length * star ((-1 : ℂ) ^ (lI r).length) = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  unfold TcOf UgOf
  rw [UgOf_neg_list]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul]

lemma TaOf_neg (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TaOf (-X) Y = TaOf X Y := by
  have h : (-1 : ℂ) ^ (lI r).length * star ((-1 : ℂ) ^ (lI r).length) = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h' : star ((-1 : ℂ) ^ (lI r).length) * (-1 : ℂ) ^ (lI r).length = 1 := by
    rw [mul_comm]; exact h
  unfold TaOf UgOf
  rw [UgOf_neg_list]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h', one_smul]

lemma thA_cj (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) : cj (thA j X) = thA j (cj X) := by
  ext p p'
  simp only [cj_apply, thA_apply, thF]
  split_ifs <;> simp

lemma UgOf_cj (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    cj (UgOf X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) = UgOf (cj X) := by
  unfold UgOf
  induction (lI r) with
  | nil => simp [cj_one]
  | cons j l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, cj_mul, ih, thA_cj]

lemma TcOf_cj (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TcOf (cj X) (cj Y) = cj (TcOf X Y) := by
  unfold TcOf
  rw [← ptrA_cj, cj_mul, cj_mul, cj_conjTranspose, cj_siteHom, UgOf_cj]

lemma TaOf_cj (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TaOf (cj X) (cj Y) = cj (TaOf X Y) := by
  unfold TaOf
  rw [← ptrA_cj, cj_mul, cj_mul, cj_conjTranspose, cj_siteHom, UgOf_cj]

lemma TcOf_conjTranspose (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TcOf X Yᴴ = (TcOf X Y)ᴴ := by
  unfold TcOf
  rw [ptrA_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom, Matrix.mul_assoc]

lemma TaOf_conjTranspose (X : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TaOf X Yᴴ = (TaOf X Y)ᴴ := by
  unfold TaOf
  rw [ptrA_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom, Matrix.mul_assoc]

namespace Gate

variable (G : Gate α d)

/-- Covariance: if `(ρ ⊗ g)^* R (ρ ⊗ g) = R` then `𝒯_I(g^{⊗I} Y g^{*⊗I}) = g^{⊗I} 𝒯_I(Y) g^{*⊗I}`. -/
lemma TcU_tp_of {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (hc : (ρ ⊗ₖ g)ᴴ * G.R * (ρ ⊗ₖ g) = G.R) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcU (tp g * Y * tp gᴴ) = tp g * G.TcU Y * tp gᴴ := by
  rw [TcU_eq_TcOf, TcOf_conj hρ hg, hc]; rfl

lemma TcA_tp_of {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (hc : (ρ ⊗ₖ g)ᴴ * G.R * (ρ ⊗ₖ g) = G.R) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcA (tp g * Y * tp gᴴ) = tp g * G.TcA Y * tp gᴴ := by
  rw [TcA_eq_TaOf, TaOf_conj hρ hg, hc]; rfl

/-- Reality: if `(V ⊗ θ)^* R (V ⊗ θ) = -\bar R` then `𝒯_I` commutes with
`κ(Y) = θ^{⊗I} \bar Y θ^{*⊗I}`. -/
lemma TcU_kap_of {V : Matrix α α ℂ} {θ : Matrix (Fin d) (Fin d) ℂ} (hV : V * Vᴴ = 1)
    (hθ : θ * θᴴ = 1) (hk : (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcU (tp θ * cj Y * tp θᴴ) = tp θ * cj (G.TcU Y) * tp θᴴ := by
  rw [TcU_eq_TcOf, TcOf_conj hV hθ, hk, TcOf_neg, TcOf_cj]; rfl

lemma TcA_kap_of {V : Matrix α α ℂ} {θ : Matrix (Fin d) (Fin d) ℂ} (hV : V * Vᴴ = 1)
    (hθ : θ * θᴴ = 1) (hk : (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcA (tp θ * cj Y * tp θᴴ) = tp θ * cj (G.TcA Y) * tp θᴴ := by
  rw [TcA_eq_TaOf, TaOf_conj hV hθ, hk, TaOf_neg, TaOf_cj]; rfl

lemma TcU_conjTranspose' (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcU Yᴴ = (G.TcU Y)ᴴ :=
  TcOf_conjTranspose G.R Y

lemma TcA_conjTranspose' (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcA Yᴴ = (G.TcA Y)ᴴ :=
  TaOf_conjTranspose G.R Y

end Gate

end Channel

/-! ### Maps of `ℋ` that commute with the rows -/

section Rows

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

/-- A continuous map of `ℋ` preserving every `ℋ_Λ` and acting on every `Alg_I` by a map `φ` that
commutes with the finite channels commutes with `T`. -/
lemma comm_Trow_of {σ : Hs d → Hs d} (hσ : Continuous σ)
    (hHL : ∀ (Λ : Set ℤ) (Y : Hs d), Y ∈ HL Λ → σ Y ∈ HL Λ)
    (φ : ∀ r : ℕ, Matrix (Cfg d r) (Cfg d r) ℂ → Matrix (Cfg d r) (Cfg d r) ℂ)
    (htm : ∀ (a : ℤ) (r : ℕ) (Y : Hs d), toMat a r (σ Y) = φ r (toMat a r Y))
    (hU : ∀ (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), φ r (G.TcU Y) = G.TcU (φ r Y)) (v : Hs d) :
    σ (G.Trow v) = G.Trow (σ v) := by
  refine mem_of_local (S := {v | σ (G.Trow v) = G.Trow (σ v)})
    (isClosed_eq (hσ.comp G.Trow.continuous) (G.Trow.continuous.comp hσ)) (fun a r Y => ?_) v
  show σ (G.Trow (emb a r Y)) = G.Trow (σ (emb a r Y))
  refine ext_of_toMat (a.natAbs + r) fun N hN => ?_
  have hx : emb a r Y ∈ HL (Set.Iic (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono (fun y hy => by
      simp only [Iv, Set.mem_ofPred_eq] at hy; simp only [Set.mem_Iic]; push_cast; omega)
      (emb_mem a Y)
  rw [htm, G.toMat_Trow hx, G.toMat_Trow (hHL _ _ hx), htm, hU]

lemma comm_TrowA_of {σ : Hs d → Hs d} (hσ : Continuous σ)
    (hHL : ∀ (Λ : Set ℤ) (Y : Hs d), Y ∈ HL Λ → σ Y ∈ HL Λ)
    (φ : ∀ r : ℕ, Matrix (Cfg d r) (Cfg d r) ℂ → Matrix (Cfg d r) (Cfg d r) ℂ)
    (htm : ∀ (a : ℤ) (r : ℕ) (Y : Hs d), toMat a r (σ Y) = φ r (toMat a r Y))
    (hU : ∀ (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), φ r (G.TcA Y) = G.TcA (φ r Y)) (v : Hs d) :
    σ (G.TrowA v) = G.TrowA (σ v) := by
  refine mem_of_local (S := {v | σ (G.TrowA v) = G.TrowA (σ v)})
    (isClosed_eq (hσ.comp G.TrowA.continuous) (G.TrowA.continuous.comp hσ)) (fun a r Y => ?_) v
  show σ (G.TrowA (emb a r Y)) = G.TrowA (σ (emb a r Y))
  refine ext_of_toMat (a.natAbs + r) fun N hN => ?_
  have hx : emb a r Y ∈ HL (Set.Ici (-(N : ℤ))) :=
    HL_mono (fun y hy => by
      simp only [Iv, Set.mem_ofPred_eq] at hy; simp only [Set.mem_Ici]; omega) (emb_mem a Y)
  rw [htm, G.toMat_TrowA hx, G.toMat_TrowA (hHL _ _ hx), htm, hU]

/-- `κ = Γ_θ ∘ \bar{·}`: `κ(Y) = θ^{⊗ℤ} \bar Y θ^{*⊗ℤ}`. -/
def Kap {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (Y : Hs d) : Hs d :=
  Gam hθ ((Cj d).app Y)

lemma continuous_Kap {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) : Continuous (Kap hθ) :=
  (Gam hθ).continuous.comp (Cj d).continuous_app

lemma Kap_mem_HL {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) {Λ : Set ℤ} {Y : Hs d}
    (hY : Y ∈ HL Λ) : Kap hθ Y ∈ HL Λ :=
  Gam_mem_HL hθ ((Cj d).app_mem_HL hY)

lemma toMat_Kap {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (a : ℤ) (r : ℕ) (Y : Hs d) :
    toMat a r (Kap hθ Y) = tp θ * cj (toMat a r Y) * tp θᴴ := by
  rw [Kap, toMat_Gam, toMat_Cj]

lemma EL_Kap {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (Λ : Set ℤ) (Y : Hs d) :
    EL Λ (Kap hθ Y) = Kap hθ (EL Λ Y) := by
  rw [Kap, Kap, ← Gam_EL, (Cj d).EL_app]

lemma Kap_add {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (Y Y' : Hs d) :
    Kap hθ (Y + Y') = Kap hθ Y + Kap hθ Y' := by
  rw [Kap, Kap, Kap, WMap.app_add, map_add]

lemma Kap_real_smul {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (t : ℝ) (Y : Hs d) :
    Kap hθ ((t : ℂ) • Y) = (t : ℂ) • Kap hθ Y := by
  rw [Kap, Kap, WMap.app_real_smul, map_smul]

lemma Kap_emb {θ : Matrix (Fin d) (Fin d) ℂ} (hθ : θ * θᴴ = 1) (a : ℤ) {r : ℕ}
    (M : Matrix (Cfg d r) (Cfg d r) ℂ) : Kap hθ (emb a r M) = emb a r (tp θ * cj M * tp θᴴ) := by
  rw [Kap, (Cj d).app_emb (fun a Y => toMat_Cj a r Y), Gam_emb]

lemma Adj_emb (a : ℤ) {r : ℕ} (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Adj d).app (emb a r M) = emb a r Mᴴ :=
  (Adj d).app_emb (fun a Y => toMat_Adj a r Y) a M

lemma emb_neg (a : ℤ) {r : ℕ} (M : Matrix (Cfg d r) (Cfg d r) ℂ) : emb a r (-M) = -emb a r M := by
  rw [← neg_one_smul ℂ M, emb_smul, neg_one_smul]

/-- `Γ_g T = T Γ_g` if `(ρ ⊗ g)^* R (ρ ⊗ g) = R`. -/
theorem Gate.Gam_Trow_of {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (hc : (ρ ⊗ₖ g)ᴴ * G.R * (ρ ⊗ₖ g) = G.R) (v : Hs d) :
    Gam hg (G.Trow v) = G.Trow (Gam hg v) :=
  comm_Trow_of G (Gam hg).continuous (fun _ _ h => Gam_mem_HL hg h) (fun _ M => tp g * M * tp gᴴ)
    (fun a r Y => toMat_Gam hg a r Y) (fun _ Y => (G.TcU_tp_of hρ hg hc Y).symm) v

theorem Gate.Gam_TrowA_of {ρ : Matrix α α ℂ} {g : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ * ρᴴ = 1)
    (hg : g * gᴴ = 1) (hc : (ρ ⊗ₖ g)ᴴ * G.R * (ρ ⊗ₖ g) = G.R) (v : Hs d) :
    Gam hg (G.TrowA v) = G.TrowA (Gam hg v) :=
  comm_TrowA_of G (Gam hg).continuous (fun _ _ h => Gam_mem_HL hg h) (fun _ M => tp g * M * tp gᴴ)
    (fun a r Y => toMat_Gam hg a r Y) (fun _ Y => (G.TcA_tp_of hρ hg hc Y).symm) v

/-- `κ T = T κ` if `(V ⊗ θ)^* R (V ⊗ θ) = -\bar R`. -/
theorem Gate.Kap_Trow_of {V : Matrix α α ℂ} {θ : Matrix (Fin d) (Fin d) ℂ} (hV : V * Vᴴ = 1)
    (hθ : θ * θᴴ = 1) (hk : (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R) (v : Hs d) :
    Kap hθ (G.Trow v) = G.Trow (Kap hθ v) :=
  comm_Trow_of G (continuous_Kap hθ) (fun _ _ h => Kap_mem_HL hθ h)
    (fun _ M => tp θ * cj M * tp θᴴ) (toMat_Kap hθ) (fun _ Y => (G.TcU_kap_of hV hθ hk Y).symm) v

theorem Gate.Kap_TrowA_of {V : Matrix α α ℂ} {θ : Matrix (Fin d) (Fin d) ℂ} (hV : V * Vᴴ = 1)
    (hθ : θ * θᴴ = 1) (hk : (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R) (v : Hs d) :
    Kap hθ (G.TrowA v) = G.TrowA (Kap hθ v) :=
  comm_TrowA_of G (continuous_Kap hθ) (fun _ _ h => Kap_mem_HL hθ h)
    (fun _ M => tp θ * cj M * tp θᴴ) (toMat_Kap hθ) (fun _ Y => (G.TcA_kap_of hV hθ hk Y).symm) v

/-- `T(Y^*) = (TY)^*`. -/
theorem Gate.Adj_Trow (v : Hs d) : (Adj d).app (G.Trow v) = G.Trow ((Adj d).app v) :=
  comm_Trow_of G (Adj d).continuous_app (fun _ _ h => (Adj d).app_mem_HL h) (fun _ M => Mᴴ)
    (toMat_Adj) (fun _ Y => (G.TcU_conjTranspose' Y).symm) v

theorem Gate.Adj_TrowA (v : Hs d) : (Adj d).app (G.TrowA v) = G.TrowA ((Adj d).app v) :=
  comm_TrowA_of G (Adj d).continuous_app (fun _ _ h => (Adj d).app_mem_HL h) (fun _ M => Mᴴ)
    (toMat_Adj) (fun _ Y => (G.TcA_conjTranspose' Y).symm) v

end Rows

/-! ### The symmetric set of lem:reality -/

section SymSet

variable {θ : Matrix (Fin d) (Fin d) ℂ} {hθ : θ * θᴴ = 1} {K : Type*}
  {g : K → Matrix (Fin d) (Fin d) ℂ} {hg : ∀ k, g k * (g k)ᴴ = 1}

variable (hθ hg) in
/-- The set `ℛ` of lem:reality: the vectors `Y` with `Y^* = Y`, `κ(Y) = -Y` and `Γ_{g_k} Y = Y`
for every `k`. -/
def SymSet : Set (Hs d) := {Y | (Adj d).app Y = Y ∧ Kap hθ Y = -Y ∧ ∀ k, Gam (hg k) Y = Y}

lemma isClosed_SymSet : IsClosed (SymSet hθ hg) := by
  have h1 : IsClosed {Y : Hs d | (Adj d).app Y = Y} :=
    isClosed_eq (Adj d).continuous_app continuous_id
  have h2 : IsClosed {Y : Hs d | Kap hθ Y = -Y} := isClosed_eq (continuous_Kap hθ) continuous_neg
  have h3 : IsClosed {Y : Hs d | ∀ k, Gam (hg k) Y = Y} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (Gam (hg k)).continuous continuous_id
  exact h1.inter (h2.inter h3)

lemma zero_mem_SymSet : (0 : Hs d) ∈ SymSet hθ hg := by
  have h1 : (Adj d).app 0 = 0 := by simpa using (Adj d).app_real_smul 0 0
  have h2 : Kap hθ 0 = 0 := by simpa using Kap_real_smul hθ 0 0
  exact ⟨h1, by rw [h2, neg_zero], fun k => map_zero _⟩

lemma add_mem_SymSet {Y Y' : Hs d} (hY : Y ∈ SymSet hθ hg) (hY' : Y' ∈ SymSet hθ hg) :
    Y + Y' ∈ SymSet hθ hg :=
  ⟨by rw [WMap.app_add, hY.1, hY'.1], by rw [Kap_add, hY.2.1, hY'.2.1, neg_add],
    fun k => by rw [map_add, hY.2.2 k, hY'.2.2 k]⟩

lemma smul_mem_SymSet {Y : Hs d} (hY : Y ∈ SymSet hθ hg) (t : ℝ) :
    (t : ℂ) • Y ∈ SymSet hθ hg :=
  ⟨by rw [WMap.app_real_smul, hY.1], by rw [Kap_real_smul, hY.2.1, smul_neg],
    fun k => by rw [map_smul, hY.2.2 k]⟩

lemma sum_mem_SymSet {ι : Type*} (t : Finset ι) {f : ι → Hs d}
    (h : ∀ i ∈ t, f i ∈ SymSet hθ hg) : ∑ i ∈ t, f i ∈ SymSet hθ hg := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_SymSet
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_SymSet (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma EL_mem_SymSet {Y : Hs d} (hY : Y ∈ SymSet hθ hg) (Λ : Set ℤ) : EL Λ Y ∈ SymSet hθ hg :=
  ⟨by rw [← WMap.EL_app, hY.1], by rw [← EL_Kap, hY.2.1, map_neg],
    fun k => by rw [Gam_EL, hY.2.2 k]⟩

section Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

/-- The row `T` of a gate with the symmetries `(V ⊗ θ)^* R (V ⊗ θ) = -\bar R` and
`(ρ_k ⊗ g_k)^* R (ρ_k ⊗ g_k) = R` maps `ℛ` into itself. -/
theorem Gate.Trow_mem_SymSet
    (hV : ∃ V : Matrix α α ℂ, V * Vᴴ = 1 ∧ (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R)
    (hρ : ∀ k, ∃ ρ : Matrix α α ℂ, ρ * ρᴴ = 1 ∧ (ρ ⊗ₖ g k)ᴴ * G.R * (ρ ⊗ₖ g k) = G.R)
    {Y : Hs d} (hY : Y ∈ SymSet hθ hg) : G.Trow Y ∈ SymSet hθ hg := by
  obtain ⟨V, hV1, hV2⟩ := hV
  refine ⟨by rw [G.Adj_Trow, hY.1], by rw [G.Kap_Trow_of hV1 hθ hV2, hY.2.1, map_neg],
    fun k => ?_⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := hρ k
  rw [G.Gam_Trow_of hρ1 (hg k) hρ2, hY.2.2 k]

theorem Gate.TrowA_mem_SymSet
    (hV : ∃ V : Matrix α α ℂ, V * Vᴴ = 1 ∧ (V ⊗ₖ θ)ᴴ * G.R * (V ⊗ₖ θ) = -cj G.R)
    (hρ : ∀ k, ∃ ρ : Matrix α α ℂ, ρ * ρᴴ = 1 ∧ (ρ ⊗ₖ g k)ᴴ * G.R * (ρ ⊗ₖ g k) = G.R)
    {Y : Hs d} (hY : Y ∈ SymSet hθ hg) : G.TrowA Y ∈ SymSet hθ hg := by
  obtain ⟨V, hV1, hV2⟩ := hV
  refine ⟨by rw [G.Adj_TrowA, hY.1], by rw [G.Kap_TrowA_of hV1 hθ hV2, hY.2.1, map_neg],
    fun k => ?_⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := hρ k
  rw [G.Gam_TrowA_of hρ1 (hg k) hρ2, hY.2.2 k]

end Gate

/-- `ℛ` is stable under the rows of a gate family whose gates have the two symmetries. -/
theorem rowStable_SymSet (Fm : GateFam d)
    (hV : ∀ t, ∃ V : Matrix (Fm.α t) (Fm.α t) ℂ, V * Vᴴ = 1 ∧
      (V ⊗ₖ θ)ᴴ * (Fm.G t).R * (V ⊗ₖ θ) = -cj (Fm.G t).R)
    (hρ : ∀ t k, ∃ ρ : Matrix (Fm.α t) (Fm.α t) ℂ, ρ * ρᴴ = 1 ∧
      (ρ ⊗ₖ g k)ᴴ * (Fm.G t).R * (ρ ⊗ₖ g k) = (Fm.G t).R) :
    RowStable Fm (SymSet hθ hg) := by
  refine ⟨fun t Λ Y hY => EL_mem_SymSet ((Fm.G t).Trow_mem_SymSet (hV t) (hρ t) hY) Λ,
    fun t Λ Y hY => EL_mem_SymSet ((Fm.G t).TrowA_mem_SymSet (hV t) (hρ t) hY) Λ,
    fun N f hf => ?_⟩
  have e : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact smul_mem_SymSet (sum_mem_SymSet _ hf) _

/-! #### One-site parts -/

variable (d) in
/-- `Cfg d 1 ≃ Fin d`. -/
def cfgOne : Cfg d 1 ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)

lemma reindex_tp_one (g : Matrix (Fin d) (Fin d) ℂ) :
    reindex (cfgOne d) (cfgOne d) (tp g : Matrix (Cfg d 1) (Cfg d 1) ℂ) = g := by
  ext i j
  simp [reindex_apply, tp, tpv, cfgOne]

lemma reindex_mul' {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : β ≃ γ) (A B : Matrix β β ℂ) : reindex e e (A * B) = reindex e e A * reindex e e B :=
  (reindexAlgEquiv ℂ ℂ e).map_mul A B

lemma toMat_neg (a : ℤ) (r : ℕ) (Y : Hs d) : toMat a r (-Y) = -toMat a r Y := by
  rw [← neg_one_smul ℂ Y, toMat_smul, neg_one_smul]

lemma wd_one (x : ℤ) (a : Lt d) : wd x (fun _ : Fin 1 => a) = Finsupp.single x a := by
  refine Finsupp.ext fun y => ?_
  by_cases h : y = x
  · subst h
    have := wd_apply_add y (fun _ : Fin 1 => a) 0
    simpa using this
  · rw [wd_apply_out _ _ (by omega), Finsupp.single_apply, ite_eq_right_iff.2 fun h' => absurd h'.symm h]

/-- If no nonzero matrix `M` on one site has the three symmetries (`M^* = M`,
`θ \bar M θ^* = -M`, `g_k M g_k^* = M`), the one-site restrictions of the elements of `ℛ`
vanish. -/
theorem toMat_one_SymSet
    (hM : ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M → θ * cj M * θᴴ = -M →
      (∀ k, g k * M * (g k)ᴴ = M) → M = 0)
    {Y : Hs d} (hY : Y ∈ SymSet hθ hg) (x : ℤ) : toMat x 1 Y = 0 := by
  have hcj : ∀ M : Matrix (Cfg d 1) (Cfg d 1) ℂ,
      cj (reindex (cfgOne d) (cfgOne d) M) = reindex (cfgOne d) (cfgOne d) (cj M) :=
    fun M => by ext; rfl
  have hneg : ∀ M : Matrix (Cfg d 1) (Cfg d 1) ℂ,
      reindex (cfgOne d) (cfgOne d) (-M) = -reindex (cfgOne d) (cfgOne d) M := fun M => by ext; rfl
  have key : reindex (cfgOne d) (cfgOne d) (toMat x 1 Y) = 0 := by
    apply hM
    · rw [conjTranspose_reindex, ← toMat_Adj, hY.1]
    · have h := toMat_Kap hθ x 1 Y
      rw [hY.2.1, toMat_neg] at h
      rw [← hneg, h, reindex_mul', reindex_mul', ← hcj, reindex_tp_one, reindex_tp_one]
    · intro k
      have h := toMat_Gam (hg k) x 1 Y
      rw [hY.2.2 k] at h
      conv_rhs => rw [h]
      rw [reindex_mul', reindex_mul', reindex_tp_one, reindex_tp_one]
  ext i j
  have := congrFun (congrFun key (cfgOne d i)) (cfgOne d j)
  simpa [reindex_apply] using this

/-- lem:reality, last claim: under the hypothesis of `toMat_one_SymSet`, the elements of `ℛ` lie in
`ℋ_0` and have no one-site part at any site. -/
theorem symSet_noOneSite
    (hM : ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M → θ * cj M * θᴴ = -M →
      (∀ k, g k * M * (g k)ᴴ = M) → M = 0)
    {Y : Hs d} (hY : Y ∈ SymSet hθ hg) : Y ∈ H0 ∧ ∀ x : ℤ, NoOneSite x Y := by
  have hc : ∀ (x : ℤ) (a : Lt d), (Y : Word d → ℂ) (Finsupp.single x a) = 0 := fun x a => by
    rw [← wd_one, ← cf_toMat, toMat_one_SymSet hM hY x]
    simp [cf]
  refine ⟨?_, fun x a _ => hc x a⟩
  rw [mem_H0]
  simpa using hc 0 0

end SymSet

end Kpz.Rows
