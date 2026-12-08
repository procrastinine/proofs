import Kpz.Rows.GateFresh
import Kpz.CurrentBound.ColumnCore
import Kpz.LaxFamily.Create

/-!
# lem:column for one row of an arbitrary gate

For a gate `G` on `Aux ⊗ ℂ^d` (in the application, the gate `R^{(n)} ⋯ R^{(1)}` of `n` stacked
registers, `Gate.pow`), on `R + 1` + `m + 1` sites (Lean sites `0, …, R` carry `O`, site `R` is
the manuscript's site `0`; the bond `{R + m, R + m + 1}` is the manuscript's `{m, m+1}`):

`Tr((1 ⊗ (O ⊗ 1))^* 𝐔^* (1 ⊗ X) 𝐔) = d^{m+1} Λ_O(C A^m v)`   (`Gate.pairing_eq`)

for `X = Σ_t x'_t ⊗ x''_t` at the bond, where, on `End(Aux ⊗ ℂ^d)`, `Φ Z = R^* Z R`,
`A = τ_site ∘ Φ` (`Gate.Aop`), `C = (1 - τ_site) ∘ Φ` (`Gate.Cop`),
`v = Σ_t τ_site(R^*(1⊗x''_t)R) ⊗ x'_t` (`Gate.vOf`), and
`Λ_O(Z) = Tr((1⊗O)^* 𝐔_{<R}^* (Z at site R) 𝐔_{<R})` (`Gate.LamO`) depends only on `O`
(proof of lem:column). The sites are processed one at a time from the right
(`Gate.peel_one`, `Gate.peel_last`, `Gate.peel_mid`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Rows

open Kpz.Lax Kpz.Rows.Finite
open Kpz.LaxFamily (SU_star SU_commutes)
open Kpz.CurrentBound (siteHom auxHom siteHom_apply auxHom_apply hn hn_sq hn_nonneg ptrS)

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]

/-! ### Extension of a window by sites on the right -/

section Ext

variable {R k : ℕ}

variable (α) in
/-- `Aux × Cfg d (R + k) ≃ (Aux × Cfg d R) × Cfg d k`. -/
def eXg : α × Cfg d (R + k) ≃ (α × Cfg d R) × Cfg d k :=
  (Equiv.prodCongr (Equiv.refl _) eC).trans (Equiv.prodAssoc _ _ _).symm

lemma eXg_apply (a : α) (c : Cfg d (R + k)) :
    eXg α (d := d) (R := R) (k := k) (a, c)
      = ((a, fun i => c (Fin.castAdd k i)), fun i => c (Fin.natAdd R i)) := by
  simp [eXg, eC_apply]

variable (α k) in
/-- `k` more sites on the right: `Z ↦ Z ⊗ 1`. -/
def xE : Matrix (α × Cfg d R) (α × Cfg d R) ℂ →ₐ[ℂ] Matrix (α × Cfg d (R + k)) (α × Cfg d (R + k)) ℂ :=
  embA (eXg α)

lemma xE_site (Y : Matrix (Cfg d R) (Cfg d R) ℂ) :
    xE α k (siteHom α (Cfg d R) Y) = siteHom α (Cfg d (R + k)) (Finite.padR k Y) := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [xE, embA_apply, eXg_apply, eXg_apply]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Finite.padR_apply]
  split_ifs <;> simp

lemma xE_aux (M : Matrix α α ℂ) :
    xE α k (auxHom α (Cfg d R) M) = auxHom α (Cfg d (R + k)) M := by
  ext ⟨ρ, c⟩ ⟨ρ', c'⟩
  rw [xE, embA_apply, eXg_apply, eXg_apply]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · rw [if_neg h, mul_zero]
    have := (eq_iff_split c c').not.mp h
    by_cases h1 : (fun i => c (Fin.castAdd k i)) = (fun i => c' (Fin.castAdd k i))
    · rw [if_pos h1, mul_one, if_neg (fun h2 => this ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, mul_zero, zero_mul]

lemma xE_thA (j : Fin R) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    xE α k (thA j X) = thA (Fin.castAdd k j) X := by
  have := algHom_ext_kron ((xE α k (d := d) (R := R)).comp (thA j)) (thA (Fin.castAdd k j))
    (fun M => by rw [AlgHom.comp_apply, thA_aux, thA_aux, xE_aux])
    (fun Y => by rw [AlgHom.comp_apply, thA_site, thA_site, xE_site, Finite.padR_loc]) X
  exact this

lemma conjTranspose_xE (Z : Matrix (α × Cfg d R) (α × Cfg d R) ℂ) :
    (xE α k Z)ᴴ = xE α k Zᴴ := conjTranspose_embA _ _

lemma trace_xE (Z : Matrix (α × Cfg d R) (α × Cfg d R) ℂ) :
    trace (xE α k Z) = ((d : ℂ) ^ k) * trace Z := by
  rw [xE, trace_embA]
  congr 1
  simp

lemma Gate.xE_Uk (G : Gate α d) : ∀ l, l ≤ R →
    xE α k (G.Uk (r := R) l) = G.Uk (r := R + k) l := by
  intro l hl
  induction l with
  | zero => show xE α k 1 = 1; exact map_one _
  | succ l ih =>
    rw [G.Uk_succ (by omega : l < R), G.Uk_succ (by omega : l < R + k), map_mul, ih (by omega),
      Gate.Rg, Gate.Rg, xE_thA]
    rfl

end Ext

namespace Gate

variable (G : Gate α d)

/-! ### Processing the sites one at a time -/

section Peel

variable {r : ℕ}

lemma conj_Rg_thA (j : Fin r) (Z : Matrix (α × Fin d) (α × Fin d) ℂ) :
    (G.Rg j)ᴴ * thA j Z * G.Rg j = thA j (G.Rᴴ * Z * G.R) := by
  unfold Rg; rw [← thA_conjTranspose, ← map_mul, ← map_mul]

lemma SU_comm_Uk {k : ℕ} (hk : k < r) : ∀ k', k' ≤ k → (SU α ⟨k, hk⟩).Comm (G.Uk (r := r) k')
  | 0, _ => fun a b => by simp [Uk]
  | k' + 1, h => by
    rw [G.Uk_succ (by omega : k' < r)]
    refine MU.comm_mul _ (G.SU_comm_Rg fun e => ?_).1 (SU_comm_Uk hk k' (by omega))
    have := congrArg Fin.val e; simp at this; omega

lemma SU_ptr_siteHom (k : Fin r) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (SU α k).ptr (siteHom α (Cfg d r) Y) = siteHom α (Cfg d r) ((siteMU k).ptr Y) :=
  MU.ptr_map _ _ _

/-- One site where `W` has the identity letter: the gate can be replaced by `τ_site(R^* · R)`. -/
lemma peel_one (k : ℕ) (hk : k < r) (W : Matrix (α × Cfg d r) (α × Cfg d r) ℂ)
    (hW : (SU α ⟨k, hk⟩).Comm W) (Z : Matrix (α × Fin d) (α × Fin d) ℂ)
    (H : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (hH1 : (SU α ⟨k, hk⟩).Comm H)
    (hH2 : Commute H (G.Rg ⟨k, hk⟩)) :
    trace (W * (G.Uk (k + 1))ᴴ * (thA ⟨k, hk⟩ Z * H) * G.Uk (k + 1))
      = trace (W * (G.Uk k)ᴴ * (auxHom α (Cfg d r) (ptrS (G.Rᴴ * Z * G.R)) * H) * G.Uk k) := by
  set V := G.Rg ⟨k, hk⟩ with hV
  set U := G.Uk (r := r) k with hU
  have e1 : Vᴴ * (thA ⟨k, hk⟩ Z * H) * V = thA ⟨k, hk⟩ (G.Rᴴ * Z * G.R) * H := by
    rw [← conj_Rg_thA, ← hV]
    calc Vᴴ * (thA ⟨k, hk⟩ Z * H) * V = Vᴴ * thA ⟨k, hk⟩ Z * (H * V) := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * thA ⟨k, hk⟩ Z * (V * H) := by rw [hH2.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [G.Uk_succ hk, conjTranspose_mul]
  have e2 : W * (Uᴴ * Vᴴ) * (thA ⟨k, hk⟩ Z * H) * (V * U)
      = W * Uᴴ * (Vᴴ * (thA ⟨k, hk⟩ Z * H) * V) * U := by simp only [Matrix.mul_assoc]
  rw [← hV, ← hU, e2, e1, Kpz.CurrentBound.tr4, Kpz.CurrentBound.tr4]
  have hQ : (SU α ⟨k, hk⟩).Comm (H * (U * W * Uᴴ)) := by
    have hUc := G.SU_comm_Uk hk k le_rfl
    exact MU.comm_mul _ hH1 (MU.comm_mul _ (MU.comm_mul _ hUc hW)
      (comm_conjTranspose_of (SU_star _) hUc))
  have e3 : thA ⟨k, hk⟩ (G.Rᴴ * Z * G.R) * H * (U * W * Uᴴ)
      = thA ⟨k, hk⟩ (G.Rᴴ * Z * G.R) * (H * (U * W * Uᴴ)) := Matrix.mul_assoc _ _ _
  have e4 : auxHom α (Cfg d r) (ptrS (G.Rᴴ * Z * G.R)) * H * (U * W * Uᴴ)
      = auxHom α (Cfg d r) (ptrS (G.Rᴴ * Z * G.R)) * (H * (U * W * Uᴴ)) :=
    Matrix.mul_assoc _ _ _
  rw [e3, e4, ← (SU α ⟨k, hk⟩).trace_ptr, (SU α ⟨k, hk⟩).ptr_mul_right hQ, ptr_thA]

/-- The last site processed before the support of `O`: its letters in `W` are traceless, so the
identity-letter part of the output drops out. -/
lemma peel_last (k : ℕ) (hk : k < r) (W : Matrix (α × Cfg d r) (α × Cfg d r) ℂ)
    (hW : (SU α ⟨k, hk⟩).ptr W = 0) (Z : Matrix (α × Fin d) (α × Fin d) ℂ) :
    trace (W * (G.Uk (k + 1))ᴴ * thA ⟨k, hk⟩ Z * G.Uk (k + 1))
      = trace (W * (G.Uk k)ᴴ * thA ⟨k, hk⟩ (G.Rᴴ * Z * G.R
          - auxHom α (Fin d) (ptrS (G.Rᴴ * Z * G.R))) * G.Uk k) := by
  set V := G.Rg ⟨k, hk⟩ with hV
  set U := G.Uk (r := r) k with hU
  rw [G.Uk_succ hk, conjTranspose_mul]
  have e2 : W * (Uᴴ * Vᴴ) * thA ⟨k, hk⟩ Z * (V * U)
      = W * Uᴴ * (Vᴴ * thA ⟨k, hk⟩ Z * V) * U := by simp only [Matrix.mul_assoc]
  rw [← hV, ← hU, e2, hV, conj_Rg_thA, Kpz.CurrentBound.tr4, Kpz.CurrentBound.tr4, map_sub,
    thA_aux, Matrix.sub_mul, trace_sub]
  have hUc := G.SU_comm_Uk hk k le_rfl
  have hP : (SU α ⟨k, hk⟩).Comm (auxHom α (Cfg d r) (ptrS (G.Rᴴ * Z * G.R))) := by
    rw [← ptr_thA]; exact (SU α _).comm_ptr _
  have h0 : trace (auxHom α (Cfg d r) (ptrS (G.Rᴴ * Z * G.R)) * (U * W * Uᴴ)) = 0 := by
    rw [← (SU α ⟨k, hk⟩).trace_ptr, (SU α ⟨k, hk⟩).ptr_mul_left hP,
      (SU α ⟨k, hk⟩).ptr_mul_right (comm_conjTranspose_of (SU_star _) hUc),
      (SU α ⟨k, hk⟩).ptr_mul_left hUc, hW]
    simp
  rw [h0, sub_zero]

/-- The transfer map of an empty site on `End(Aux)`: `M ↦ τ_site(R^*(M ⊗ 1)R)`. -/
def Aflat (M : Matrix α α ℂ) : Matrix α α ℂ := ptrS (G.Rᴴ * auxHom α (Fin d) M * G.R)

/-- Empty sites `j, …, j+i-1`. -/
lemma peel_mid (j : ℕ) (W : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (M : Matrix α α ℂ) :
    ∀ i : ℕ, j + i ≤ r → (∀ l (hl : l < r), j ≤ l → l < j + i → (SU α ⟨l, hl⟩).Comm W) →
      trace (W * (G.Uk (j + i))ᴴ * auxHom α (Cfg d r) M * G.Uk (j + i))
        = trace (W * (G.Uk j)ᴴ * auxHom α (Cfg d r) (G.Aflat^[i] M) * G.Uk j) := by
  intro i
  induction i generalizing M with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro hji hW
    have hk : j + i < r := by omega
    have h1 := G.peel_one (j + i) hk W (hW _ hk (by omega) (by omega))
      (auxHom α (Fin d) M) 1 (MU.comm_one _) (Commute.one_left _)
    rw [thA_aux, Matrix.mul_one, Matrix.mul_one] at h1
    rw [show j + (i + 1) = j + i + 1 by omega, h1, Function.iterate_succ_apply]
    exact ih (G.Aflat M) (by omega) (fun l hl h1 h2 => hW l hl h1 (by omega))

end Peel

/-! ### The colligation representation -/

/-- `A Z = τ_site(R^* Z R)` (as an element of `End(Aux) ⊗ 1`). -/
def Aop (Z : Matrix (α × Fin d) (α × Fin d) ℂ) : Matrix (α × Fin d) (α × Fin d) ℂ :=
  auxHom α (Fin d) (ptrS (G.Rᴴ * Z * G.R))

/-- `C Z = (1 - τ_site)(R^* Z R)`. -/
def Cop (Z : Matrix (α × Fin d) (α × Fin d) ℂ) : Matrix (α × Fin d) (α × Fin d) ℂ :=
  G.Rᴴ * Z * G.R - auxHom α (Fin d) (ptrS (G.Rᴴ * Z * G.R))

/-- `v = Σ_t τ_site(R^*(1 ⊗ x''_t)R) ⊗ x'_t`. -/
def vOf {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (α × Fin d) (α × Fin d) ℂ :=
  ∑ t, auxHom α (Fin d) (ptrS (G.Rᴴ * siteHom α (Fin d) (x'' t) * G.R))
    * siteHom α (Fin d) (x' t)

/-- `Λ_O(Z) = Tr((1⊗O)^* 𝐔_{<R}^* (Z at site R) 𝐔_{<R})` on `R + 1` sites. -/
def LamO {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (Z : Matrix (α × Fin d) (α × Fin d) ℂ) : ℂ :=
  trace ((siteHom α (Cfg d (R + 1)) O)ᴴ * (G.Uk (r := R + 1) R)ᴴ * thA (Fin.last R) Z * G.Uk R)

lemma auxHom_Aflat_iter (i : ℕ) (M : Matrix α α ℂ) :
    auxHom α (Fin d) (G.Aflat^[i] M) = G.Aop^[i] (auxHom α (Fin d) M) := by
  induction i generalizing M with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

lemma trace_ext_pairing {R k : ℕ} (W₀ : Matrix (α × Cfg d (R + 1)) (α × Cfg d (R + 1)) ℂ)
    (S : Matrix (α × Fin d) (α × Fin d) ℂ) :
    trace (xE α k W₀ * (G.Uk (r := R + 1 + k) R)ᴴ * thA (Fin.castAdd k (Fin.last R)) S * G.Uk R)
      = (d : ℂ) ^ k * trace (W₀ * (G.Uk (r := R + 1) R)ᴴ * thA (Fin.last R) S * G.Uk R) := by
  rw [← xE_thA, ← G.xE_Uk (R := R + 1) (k := k) R (by omega), conjTranspose_xE, ← map_mul,
    ← map_mul, ← map_mul, trace_xE]

/-- **The colligation representation** (proof of lem:column). -/
theorem pairing_eq (R m : ℕ) (hm : 1 ≤ m) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    trace ((siteHom α (Cfg d (R + 1 + (m + 1))) (Finite.padR (m + 1) O))ᴴ
        * (G.Ug (r := R + 1 + (m + 1)))ᴴ
        * siteHom α (Cfg d (R + 1 + (m + 1)))
            (∑ t, loc (⟨R + m, by omega⟩ : Fin (R + 1 + (m + 1))) (x' t)
              * loc (⟨R + m + 1, by omega⟩ : Fin (R + 1 + (m + 1))) (x'' t))
        * G.Ug)
      = (d : ℂ) ^ (m + 1) * G.LamO O (G.Cop (G.Aop^[m] (G.vOf x' x''))) := by
  set r := R + 1 + (m + 1) with hr
  set y : Fin r := ⟨R + m, by omega⟩ with hy
  set y' : Fin r := ⟨R + m + 1, by omega⟩ with hy'
  have hyy : y ≠ y' := fun e => by have := congrArg Fin.val e; simp [hy, hy'] at this
  set W := (siteHom α (Cfg d r) (Finite.padR (m + 1) O))ᴴ with hWdef
  have hWc : ∀ l (hl : l < r), R + 1 ≤ l → (SU α ⟨l, hl⟩).Comm W := by
    intro l hl hRl
    have e : (⟨l, hl⟩ : Fin r) = Fin.natAdd (R + 1) (⟨l - (R + 1), by omega⟩ : Fin (m + 1)) := by
      ext; simp; omega
    rw [hWdef, e]
    exact comm_conjTranspose_of (SU_star _) (SU_comm_siteHom (Finite.padR_comm _ O))
  have hWp : (SU α (⟨R, by omega⟩ : Fin r)).ptr W = 0 := by
    have e : (⟨R, by omega⟩ : Fin r) = Fin.castAdd (m + 1) (Fin.last R) := by ext; simp
    rw [hWdef, ← MU.ptr_conjTranspose _ (SU_star _), e, SU_ptr_siteHom, Finite.padR_ptr, hO, map_zero,
      map_zero, conjTranspose_zero]
  -- step 1: the bond
  have hX : siteHom α (Cfg d r) (∑ t, loc y (x' t) * loc y' (x'' t))
      = ∑ t, thA y' (siteHom α (Fin d) (x'' t)) * siteHom α (Cfg d r) (loc y (x' t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [loc_comm hyy, map_mul, thA_site]
  have hstep1 : ∀ t, trace (W * (G.Uk (r := r) (R + m + 2))ᴴ
        * (thA y' (siteHom α (Fin d) (x'' t)) * siteHom α (Cfg d r) (loc y (x' t)))
        * G.Uk (R + m + 2))
      = trace (W * (G.Uk (r := r) (R + m + 1))ᴴ
        * thA y (auxHom α (Fin d) (ptrS (G.Rᴴ * siteHom α (Fin d) (x'' t) * G.R))
          * siteHom α (Fin d) (x' t)) * G.Uk (R + m + 1)) := by
    intro t
    have hH2 : Commute (siteHom α (Cfg d r) (loc y (x' t))) (G.Rg y') :=
      (G.commute_siteHom_Rg fun a b => loc_comm hyy _ _).1
    have h := G.peel_one (R + m + 1) (by omega) W (hWc _ _ (by omega))
      (siteHom α (Fin d) (x'' t)) (siteHom α (Cfg d r) (loc y (x' t)))
      (SU_comm_siteHom (comm_loc_of_ne hyy _)) hH2
    rw [h, map_mul, thA_aux, thA_site]
  have hUr : G.Ug (r := r) = G.Uk (r := r) (R + m + 2) := by
    rw [← Uk_eq_Ug, show r = R + m + 2 by omega]
  rw [hX, hUr, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  simp_rw [hstep1]
  rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← map_sum]
  -- step 2: the site `y`
  have h2 := G.peel_one (R + m) (by omega) W (hWc _ _ (by omega)) (G.vOf x' x'') 1
    (MU.comm_one _) (Commute.one_left _)
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  change trace (W * (G.Uk (R + m + 1))ᴴ * thA y (G.vOf x' x'') * G.Uk (R + m + 1)) = _
  rw [h2]
  -- step 3: the empty sites
  have h3 := G.peel_mid (r := r) (R + 1) W (ptrS (G.Rᴴ * G.vOf x' x'' * G.R)) (m - 1) (by omega)
    (fun l hl h1 _ => hWc l hl h1)
  rw [show R + 1 + (m - 1) = R + m by omega] at h3
  rw [h3]
  -- step 4: the site `R` (the manuscript's site 0)
  have e4 : auxHom α (Cfg d r) (G.Aflat^[m - 1] (ptrS (G.Rᴴ * G.vOf x' x'' * G.R)))
      = thA (⟨R, by omega⟩ : Fin r) (G.Aop^[m] (G.vOf x' x'')) := by
    rw [← thA_aux (⟨R, by omega⟩ : Fin r), auxHom_Aflat_iter]
    congr 1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Function.iterate_succ_apply]
    rfl
  rw [e4, G.peel_last R (by omega) W hWp]
  -- step 5: back to `R + 1` sites
  have e5 : (⟨R, by omega⟩ : Fin r) = Fin.castAdd (m + 1) (Fin.last R) := by ext; simp
  have eW : W = xE α (m + 1) ((siteHom α (Cfg d (R + 1)) O)ᴴ) := by
    rw [hWdef, ← conjTranspose_xE, xE_site]
  rw [e5, eW, trace_ext_pairing]
  rfl

end Gate

/-! ### The fresh maps with spectators in the register–site picture -/

section Spect

open Kpz.LaxFamily

variable {β σ : Type} [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]

lemma emb23_sum {ι : Type*} (t : Finset ι) (f : ι → Matrix (Fin d × σ) (Fin d × σ) ℂ) :
    emb23 (ι := β) (∑ i ∈ t, f i) = ∑ i ∈ t, emb23 (f i) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, Matrix.sum_apply, Finset.mul_sum]

lemma trMid_sum {ι : Type*} (t : Finset ι) (f : ι → Matrix (β × Fin d × σ) (β × Fin d × σ) ℂ) :
    trMid (∑ i ∈ t, f i) = ∑ i ∈ t, trMid (f i) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma emb23_kron_eq (Y : Matrix (Fin d) (Fin d) ℂ) (o : Matrix σ σ ℂ) :
    emb23 (ι := β) (Y ⊗ₖ o)
      = emb12 (κ' := σ) (siteHom β (Fin d) Y) * emb13 (κ := Fin d) (siteHom β σ o) := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, Matrix.mul_apply, Fintype.sum_prod_type, emb12_apply, emb13_apply,
    siteHom_apply, kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero]
  by_cases h : a = a' <;> simp [h, mul_comm]

/-- `τ_site` of a conjugated tensor product: `τ_mid((U ⊗ 1)^*(1 ⊗ Y ⊗ o)(U ⊗ 1))
= τ_site(U^*(1 ⊗ Y)U) ⊗ o`. -/
lemma trMid_conj_kron (U : Matrix (β × Fin d) (β × Fin d) ℂ) (Y : Matrix (Fin d) (Fin d) ℂ)
    (o : Matrix σ σ ℂ) :
    trMid ((emb12 (κ' := σ) U)ᴴ * emb23 (ι := β) (Y ⊗ₖ o) * emb12 U)
      = auxHom β σ (ptrS (Uᴴ * siteHom β (Fin d) Y * U)) * siteHom β σ o := by
  have hc := (emb13_one_kron_comm_emb12 (ι := β) (d := d) o U).eq
  have e : (emb12 (κ' := σ) U)ᴴ * emb23 (ι := β) (Y ⊗ₖ o) * emb12 U
      = emb13 (κ := Fin d) (1 : Matrix (β × σ) (β × σ) ℂ)
        * emb12 (Uᴴ * siteHom β (Fin d) Y * U) * emb13 (κ := Fin d) (siteHom β σ o) := by
    rw [emb23_kron_eq, emb13_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      siteHom_apply (α := β) (β := σ), hc, emb12_mul, emb12_mul, emb12_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, trMid_emb13_mul_mul, Matrix.one_mul, trMid_emb12]
  rfl

lemma trMid_conj_sum {T : Type*} [Fintype T] (U : Matrix (β × Fin d) (β × Fin d) ℂ)
    (Y : T → Matrix (Fin d) (Fin d) ℂ) (o : T → Matrix σ σ ℂ) :
    trMid ((emb12 (κ' := σ) U)ᴴ * emb23 (ι := β) (∑ t, Y t ⊗ₖ o t) * emb12 U)
      = ∑ t, auxHom β σ (ptrS (Uᴴ * siteHom β (Fin d) (Y t) * U)) * siteHom β σ (o t) := by
  rw [emb23_sum, Matrix.mul_sum, Matrix.sum_mul, trMid_sum]
  exact Finset.sum_congr rfl fun t _ => trMid_conj_kron U (Y t) (o t)

lemma trace_aux_site {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (M : Matrix γ γ ℂ) (Y : Matrix δ δ ℂ) :
    trace (auxHom γ δ M * siteHom γ δ Y) = trace M * trace Y := by
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    trace_kronecker]

/-- The bound of the fresh map with spectators, `Re τ(T^*T) ≤ a Re τ(Ỹ^*Ỹ)`, for
`Ỹ = Σ_t Y_t ⊗ o_t` with `Σ_t tr(Y_t) o_t = 0`, in unnormalized Hilbert–Schmidt norms. -/
theorem hn_sum_fresh {T : Type*} [Fintype T] [Nonempty β] [Nonempty σ] {U : Matrix (β × Fin d) (β × Fin d) ℂ}
    {a : ℝ} (hU : FreshC U a) (Y : T → Matrix (Fin d) (Fin d) ℂ) (o : T → Matrix σ σ ℂ)
    (hY : ∑ t, trace (Y t) • o t = 0) :
    hn (∑ t, auxHom β σ (ptrS (Uᴴ * siteHom β (Fin d) (Y t) * U)) * siteHom β σ (o t)) ^ 2
      ≤ a * ((Fintype.card β : ℝ) / d) * (∑ t, ∑ t', trace ((Y t)ᴴ * Y t')
          * trace ((o t)ᴴ * o t')).re := by
  set Yk : Matrix (Fin d × σ) (Fin d × σ) ℂ := ∑ t, Y t ⊗ₖ o t with hYk
  have hspec := hU.spec Yk (fun τ τ' => by
    have h := congrArg (fun X => X τ τ') hY
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    rw [← h, hYk]
    simp only [Matrix.sum_apply, kronecker_apply, Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul])
  rw [trMid_conj_sum] at hspec
  set M := ∑ t, auxHom β σ (ptrS (Uᴴ * siteHom β (Fin d) (Y t) * U)) * siteHom β σ (o t)
  have hYk' : Yk = ∑ t, auxHom (Fin d) σ (Y t) * siteHom (Fin d) σ (o t) := by
    rw [hYk]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hG : trace (Ykᴴ * Yk) = ∑ t, ∑ t', trace ((Y t)ᴴ * Y t') * trace ((o t)ᴴ * o t') := by
    rw [hYk', Kpz.CurrentBound.gram_aux_site]
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hσ : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have e1 : (ntr (Mᴴ * M)).re = (hn M ^ 2) / ((Fintype.card β : ℝ) * Fintype.card σ) := by
    rw [hn_sq, ntr, Fintype.card_prod]
    have : ((Fintype.card β * Fintype.card σ : ℕ) : ℂ)⁻¹
        = ((((Fintype.card β : ℝ) * Fintype.card σ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
    field_simp
  have e2 : (ntr (Ykᴴ * Yk)).re = (trace (Ykᴴ * Yk)).re / ((d : ℝ) * Fintype.card σ) := by
    rw [ntr, Fintype.card_prod, Fintype.card_fin]
    have : ((d * Fintype.card σ : ℕ) : ℂ)⁻¹ = ((((d : ℝ) * Fintype.card σ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
    field_simp
  rw [e1, e2, hG] at hspec
  rw [div_le_iff₀ (by positivity)] at hspec
  calc hn M ^ 2 ≤ a * ((∑ t, ∑ t', trace ((Y t)ᴴ * Y t') * trace ((o t)ᴴ * o t')).re
        / ((d : ℝ) * Fintype.card σ)) * ((Fintype.card β : ℝ) * Fintype.card σ) := hspec
    _ = _ := by field_simp

end Spect

/-! ### The bound on `w` (the functional `Λ_O`) -/

namespace Gate

section Lam

open Kpz.LaxFamily

variable {β : Type} [Fintype β] [DecidableEq β] (G : Gate β d)

/-- **lem:fresh with spectators** for the second map: for `O` whose letter at site `p` is
traceless, `‖τ_p(R_p (1 ⊗ O) R_p^*)‖² ≤ a ‖1 ⊗ O‖²` when the fresh map of `R^*` has constant
`a`. -/
theorem spect [Nonempty β] {a : ℝ} (hU : FreshC G.Rᴴ a) {r : ℕ} (p : Fin r)
    (O : Matrix (Cfg d r) (Cfg d r) ℂ) (hO : (siteMU p).ptr O = 0) :
    hn ((SU β p).ptr (G.Rg p * siteHom β (Cfg d r) O * (G.Rg p)ᴴ)) ^ 2
      ≤ a * hn (siteHom β (Cfg d r) O) ^ 2 := by
  set o : Fin d × Fin d → Matrix (Cfg d r) (Cfg d r) ℂ := fun i => (siteMU p).entr O i.1 i.2
    with ho
  set Y : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ := fun i => Kpz.CurrentBound.Yt i.1 i.2
    with hY
  have hoc : ∀ i, (siteMU p).Comm (o i) := fun i => (siteMU p).commF_entr O i.1 i.2
  have hOY : O = ∑ i, o i * loc p (Y i) := by
    have h1 := ((siteMU p).blk_entr O).symm
    have h2 := (siteMU p).sum_entr_diag O
    rw [hO, smul_zero] at h2
    unfold MU.blk at h1
    simp only [siteMU_E] at h1
    rw [Fintype.sum_prod_type]
    simp only [ho, hY, Kpz.CurrentBound.Yt, loc_sub, loc_smul, loc_one, Matrix.mul_sub,
      mul_smul_comm, Matrix.mul_one, Finset.sum_sub_distrib]
    have h3 : ∑ a, ∑ b, (if a = b then ((d : ℂ))⁻¹ else 0) • (siteMU p).entr O a b = 0 := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.smul_sum, h2, smul_zero]
    rw [h3, sub_zero]
    exact h1
  have hout : (SU β p).ptr (G.Rg p * siteHom β (Cfg d r) O * (G.Rg p)ᴴ)
      = ∑ i, auxHom β (Cfg d r) (ptrS ((G.Rᴴ)ᴴ * siteHom β (Fin d) (Y i) * G.Rᴴ))
          * siteHom β (Cfg d r) (o i) := by
    conv_lhs => rw [hOY]
    rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, MU.ptr_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e0 : G.Rg p * siteHom β (Cfg d r) (loc p (Y i)) * (G.Rg p)ᴴ
        = thA p ((G.Rᴴ)ᴴ * siteHom β (Fin d) (Y i) * G.Rᴴ) := by
      rw [conjTranspose_conjTranspose, Rg, ← thA_site, ← thA_conjTranspose, ← map_mul, ← map_mul]
    have hc' : Commute (G.Rg p) (siteHom β (Cfg d r) (o i)) :=
      (G.commute_siteHom_Rg fun a b => hoc i a b).1.symm
    have e1 : G.Rg p * (siteHom β (Cfg d r) (o i) * siteHom β (Cfg d r) (loc p (Y i)))
          * (G.Rg p)ᴴ
        = siteHom β (Cfg d r) (o i) * (G.Rg p * siteHom β (Cfg d r) (loc p (Y i)) * (G.Rg p)ᴴ) := by
      rw [← Matrix.mul_assoc, hc'.eq]; simp only [Matrix.mul_assoc]
    rw [map_mul, e1, e0, (SU β p).ptr_mul_left (SU_comm_siteHom (hoc i)), ptr_thA,
      Kpz.CurrentBound.aux_site_comm]
  have hOO : trace (Oᴴ * O)
      = ∑ i, ∑ j, ((d : ℂ)⁻¹ * trace ((Y i)ᴴ * Y j)) * trace ((o i)ᴴ * o j) := by
    conv_lhs => rw [hOY]
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQ : (siteMU p).Comm ((o i)ᴴ * o j) :=
      MU.comm_mul _ (comm_conjTranspose_of (siteMU_star p) (hoc i)) (hoc j)
    rw [conjTranspose_mul, conjTranspose_loc,
      show loc p (Y i)ᴴ * (o i)ᴴ * (o j * loc p (Y j)) = loc p (Y i)ᴴ * ((o i)ᴴ * o j) * loc p (Y j)
        by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle, loc_mul_loc, Matrix.trace_mul_comm (loc p _),
      Kpz.CurrentBound.trace_comm_loc p hQ, Matrix.trace_mul_comm (Y j)]
  have hb := hn_sum_fresh (σ := Cfg d r) hU Y o (Finset.sum_eq_zero fun i _ => by
    rw [hY]; simp only [Kpz.CurrentBound.trace_Yt, zero_smul])
  rw [hout]
  refine hb.trans (le_of_eq ?_)
  rw [Kpz.CurrentBound.hn_sq_siteHom, hn_sq, hOO]
  have e : (∑ i, ∑ j, ((d : ℂ)⁻¹ * trace ((Y i)ᴴ * Y j)) * trace ((o i)ᴴ * o j))
      = (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, ∑ j, trace ((Y i)ᴴ * Y j) * trace ((o i)ᴴ * o j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  ring

lemma trace_thA {r : ℕ} (j : Fin r) (W : Matrix (β × Fin d) (β × Fin d) ℂ) :
    trace (thA j W) = (d : ℂ) ^ (r - 1) * trace W := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have key : ∀ (M : Matrix β β ℂ) (Y : Matrix (Fin d) (Fin d) ℂ),
      trace (thA j (auxHom β (Fin d) M * siteHom β (Fin d) Y))
        = (d : ℂ) ^ (r - 1) * trace (auxHom β (Fin d) M * siteHom β (Fin d) Y) := by
    intro M Y
    rw [map_mul, thA_aux, thA_site, trace_aux_site, trace_aux_site,
      Kpz.CurrentBound.trace_loc]
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := j.2; omega⟩
    subst hr'
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  conv_lhs => rw [Kpz.Rows.Finite.kron_decomp W]
  conv_rhs => rw [Kpz.Rows.Finite.kron_decomp W]
  simp only [map_sum, map_smul, trace_sum, trace_smul, smul_eq_mul, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma hn_thA {r : ℕ} (j : Fin r) (Z : Matrix (β × Fin d) (β × Fin d) ℂ) :
    hn (thA j Z) = Real.sqrt ((d : ℝ) ^ (r - 1)) * hn Z := by
  have h : hn (thA j Z) ^ 2 = (d : ℝ) ^ (r - 1) * hn Z ^ 2 := by
    rw [hn_sq, hn_sq, ← thA_conjTranspose, ← map_mul, trace_thA]
    have : ((d : ℂ) ^ (r - 1)) = (((d : ℝ) ^ (r - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [← Real.sqrt_sq (hn_nonneg (thA j Z)), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (hn_nonneg _)]

lemma hn_siteHomG {r : ℕ} (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    hn (siteHom β (Cfg d r) Y) = Real.sqrt (Fintype.card β) * hn Y := by
  rw [← Real.sqrt_sq (hn_nonneg (siteHom β (Cfg d r) Y)), Kpz.CurrentBound.hn_sq_siteHom,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hn_nonneg _)]

/-- `R_{k+j-1} ⋯ R_k`. -/
def Useg {r : ℕ} (k : ℕ) : ℕ → Matrix (β × Cfg d r) (β × Cfg d r) ℂ
  | 0 => 1
  | j + 1 => (if h : k + j < r then G.Rg ⟨k + j, h⟩ else 1) * Useg k j

lemma Uk_add_seg {r : ℕ} (k j : ℕ) : G.Uk (r := r) (k + j) = G.Useg k j * G.Uk k := by
  induction j with
  | zero => simp [Useg]
  | succ j ih =>
    rw [← add_assoc]
    show (if h : k + j < r then G.Rg ⟨k + j, h⟩ * G.Uk (k + j) else G.Uk (k + j)) = _
    rw [ih]
    simp only [Useg]
    split_ifs <;> simp [Matrix.mul_assoc]

lemma Useg_unitary {r : ℕ} (k j : ℕ) : (G.Useg (r := r) k j)ᴴ * G.Useg k j = 1 := by
  induction j with
  | zero => simp [Useg]
  | succ j ih =>
    simp only [Useg]
    split_ifs with h
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (G.Rg _),
        (G.Rg_unitary _).1, Matrix.one_mul, ih]
    · simp [ih]

lemma SU_comm_Useg {r : ℕ} (i : Fin r) (k j : ℕ) (hik : i.val < k) :
    (SU β i).Comm (G.Useg (r := r) k j) := by
  induction j with
  | zero => exact MU.comm_one _
  | succ j ih =>
    simp only [Useg]
    refine MU.comm_mul _ ?_ ih
    split_ifs with h
    · exact (G.SU_comm_Rg fun e => by have := congrArg Fin.val e; simp at this; omega).1
    · exact MU.comm_one _

lemma SU_comm_thA {r : ℕ} {i j : Fin r} (hij : i ≠ j) (Z : Matrix (β × Fin d) (β × Fin d) ℂ) :
    (SU β i).Comm (thA j Z) := fun _ _ =>
  (commute_siteHom_thA (fun _ _ => loc_comm hij _ _) Z).eq.symm

/-- One exact-span piece (proof of lem:column): `|Λ_P(Z)| ≤ √a ‖1⊗P‖ √(d^R) ‖Z‖` when the
leftmost occupied site of `P` is `k < R`. -/
lemma lam_piece [Nonempty β] {a : ℝ} (ha : 0 ≤ a) (hU : FreshC G.Rᴴ a) {R : ℕ} (k : ℕ) (hk : k < R)
    (P : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hPk : (siteMU (⟨k, by omega⟩ : Fin (R + 1))).ptr P = 0)
    (hPc : ∀ i : Fin (R + 1), i.val < k → (siteMU i).Comm P) (Z : Matrix (β × Fin d) (β × Fin d) ℂ) :
    ‖G.LamO P Z‖
      ≤ Real.sqrt a * hn (siteHom β (Cfg d (R + 1)) P) * (Real.sqrt ((d : ℝ) ^ R) * hn Z) := by
  set kk : Fin (R + 1) := ⟨k, by omega⟩ with hkk
  set S := siteHom β (Cfg d (R + 1)) P with hS
  set M := thA (Fin.last R) Z with hM
  set V := G.Rg kk with hV
  set Q := G.Useg (r := R + 1) (k + 1) (R - (k + 1)) with hQ
  set U := G.Uk (r := R + 1) k with hU'
  have hUk : G.Uk (r := R + 1) R = Q * (V * U) := by
    rw [hQ, hV, hU', ← G.Uk_succ (by omega : k < R + 1), ← Uk_add_seg]
    rw [show k + 1 + (R - (k + 1)) = R by omega]
  set N := Qᴴ * M * Q with hN
  have hQu : Qᴴ * Q = 1 := G.Useg_unitary _ _
  have hQu' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQu
  have hUu' : U * Uᴴ = 1 := (G.Uk_unitary k).2
  have hSU : Commute U S :=
    (G.commute_Uk k fun i hi => G.commute_siteHom_Rg fun a b => hPc i hi a b).1.symm
  have hSU' : Sᴴ * Uᴴ = Uᴴ * Sᴴ := by rw [← conjTranspose_mul, ← conjTranspose_mul, hSU.eq]
  have e1 : G.LamO P Z = trace ((V * S * Vᴴ)ᴴ * N) := by
    unfold LamO
    rw [← hS, ← hM, hUk]
    calc trace (Sᴴ * (Q * (V * U))ᴴ * M * (Q * (V * U)))
        = trace (Uᴴ * (Sᴴ * (Vᴴ * N * V)) * U) := by
          rw [conjTranspose_mul, conjTranspose_mul, hN]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Sᴴ Uᴴ, hSU', Matrix.mul_assoc]
      _ = trace (Sᴴ * (Vᴴ * N * V)) := by
          rw [Matrix.trace_mul_cycle, hUu', Matrix.one_mul]
      _ = trace ((V * S * Vᴴ)ᴴ * N) := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc]
  have hkl : kk ≠ Fin.last R := fun e => by
    have h : k = R := congrArg Fin.val e
    omega
  have hNc : (SU β kk).Comm N :=
    MU.comm_mul _ (MU.comm_mul _ (comm_conjTranspose_of (SU_star _)
      (G.SU_comm_Useg kk _ _ (by simp [hkk]))) (SU_comm_thA hkl Z))
      (G.SU_comm_Useg kk _ _ (by simp [hkk]))
  have e2 : trace ((V * S * Vᴴ)ᴴ * N) = trace (((SU β kk).ptr (V * S * Vᴴ))ᴴ * N) := by
    conv_lhs => rw [← (SU β kk).ptr_of_comm hNc]
    rw [MU.trace_conjTranspose_ptr _ (SU_star _)]
  have hsp := G.spect hU kk P hPk
  have hpn : hn ((SU β kk).ptr (V * S * Vᴴ)) ≤ Real.sqrt a * hn S := by
    rw [← Real.sqrt_sq (hn_nonneg ((SU β kk).ptr (V * S * Vᴴ))),
      ← Real.sqrt_sq (hn_nonneg S), ← Real.sqrt_mul ha]
    exact Real.sqrt_le_sqrt hsp
  have hNn : hn N = Real.sqrt ((d : ℝ) ^ R) * hn Z := by
    rw [hN, Kpz.CurrentBound.hn_mul_unitary_right hQu', Kpz.CurrentBound.hn_mul_unitary_left hQu',
      hM, hn_thA]
    simp
  rw [e1, e2]
  calc ‖trace (((SU β kk).ptr (V * S * Vᴴ))ᴴ * N)‖
      ≤ hn ((SU β kk).ptr (V * S * Vᴴ)) * hn N := Kpz.CurrentBound.norm_trace_le _ _
    _ ≤ Real.sqrt a * hn S * hn N :=
        mul_le_mul_of_nonneg_right hpn (hn_nonneg _)
    _ = _ := by rw [hNn]

lemma LamO_sum {R : ℕ} {ι : Type*} (t : Finset ι)
    (P : ι → Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (Z : Matrix (β × Fin d) (β × Fin d) ℂ) :
    G.LamO (∑ i ∈ t, P i) Z = ∑ i ∈ t, G.LamO (P i) Z := by
  unfold LamO
  rw [map_sum, conjTranspose_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, trace_sum]

/-- **The bound on `w`** (proof of lem:column): for `O` on the sites `0, …, R` without one-site
part, `|Λ_O(Z)| ≤ √a √|Aux| √(d^R) √R ‖O‖ ‖Z‖` (Hilbert–Schmidt norms). -/
theorem lam_bound [Nonempty β] {a : ℝ} (ha : 0 ≤ a) (hU : FreshC G.Rᴴ a) {R : ℕ}
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (hO1 : Kpz.CurrentBound.ptrLeft O R = 0)
    (Z : Matrix (β × Fin d) (β × Fin d) ℂ) :
    ‖G.LamO O Z‖ ≤ Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R)
      * Real.sqrt R * hn O * hn Z := by
  have hsum : ∑ k ∈ range R, Kpz.CurrentBound.spanPart O k = O := by
    rw [Kpz.CurrentBound.sum_spanPart, hO1, sub_zero]
  conv_lhs => rw [← hsum]
  rw [LamO_sum]
  have hb : ∀ k ∈ range R, ‖G.LamO (Kpz.CurrentBound.spanPart O k) Z‖
      ≤ (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R) * hn Z)
        * hn (Kpz.CurrentBound.spanPart O k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := G.lam_piece ha hU k hk (Kpz.CurrentBound.spanPart O k)
      (Kpz.CurrentBound.ptr_spanPart O k (by omega))
      (fun i hi => Kpz.CurrentBound.spanPart_comm O k i hi) Z
    rw [hn_siteHomG] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  have hK : 0 ≤ Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R) * hn Z :=
    mul_nonneg (by positivity) (hn_nonneg _)
  calc ‖∑ k ∈ range R, G.LamO (Kpz.CurrentBound.spanPart O k) Z‖
      ≤ ∑ k ∈ range R, ‖G.LamO (Kpz.CurrentBound.spanPart O k) Z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range R, (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R)
        * hn Z) * hn (Kpz.CurrentBound.spanPart O k) := Finset.sum_le_sum hb
    _ = (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R) * hn Z)
        * ∑ k ∈ range R, hn (Kpz.CurrentBound.spanPart O k) := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R) * hn Z)
        * (Real.sqrt R * hn O) :=
          mul_le_mul_of_nonneg_left (Kpz.CurrentBound.sum_hn_spanPart_le O hO1) hK
    _ = _ := by ring

/-- **The bound on `v`** (proof of lem:column, by lem:fresh): `‖v‖² ≤ a |Aux|/d ‖X‖²` for the
bond operator `X = Σ_t x'_t ⊗ x''_t` whose letter at the right site is traceless. -/
theorem hn_vOf_sq [Nonempty β] {a : ℝ} (hU : FreshC G.R a) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) (h'' : ∑ t, trace (x'' t) • x' t = 0) :
    hn (G.vOf x' x'') ^ 2 ≤ a * ((Fintype.card β : ℝ) / d)
      * (∑ t, ∑ t', trace ((x'' t)ᴴ * x'' t') * trace ((x' t)ᴴ * x' t')).re :=
  hn_sum_fresh (σ := Fin d) hU x'' x' h''

end Lam

end Gate

/-! ### lem:column for one row of a gate -/

section Main

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The bond operator `Σ_t x'_t ⊗ x''_t` on the sites `y, y'`. -/
def bondOp {r : ℕ} {T : Type*} [Fintype T] (y y' : Fin r) (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  ∑ t, loc y (x' t) * loc y' (x'' t)

/-- `End(Aux ⊗ ℂ^d)` with the (unnormalized) Hilbert–Schmidt inner product. -/
abbrev EHg (β : Type) [Fintype β] (d : ℕ) : Type := EuclideanSpace ℂ ((β × Fin d) × (β × Fin d))

/-- A linear map of `End(Aux ⊗ ℂ^d)` as a continuous linear map of `EHg`. -/
def toCLg (f : Matrix (β × Fin d) (β × Fin d) ℂ →ₗ[ℂ] Matrix (β × Fin d) (β × Fin d) ℂ) :
    EHg β d →L[ℂ] EHg β d :=
  LinearMap.toContinuousLinearMap
    ((hsEquiv.toLinearMap.comp f).comp (hsEquiv (m := β × Fin d)).symm.toLinearMap)

lemma toCLg_apply (f : Matrix (β × Fin d) (β × Fin d) ℂ →ₗ[ℂ] Matrix (β × Fin d) (β × Fin d) ℂ)
    (M : Matrix (β × Fin d) (β × Fin d) ℂ) : toCLg f (hsEquiv M) = hsEquiv (f M) := by
  simp [toCLg]

lemma SU1_star : (SU1 β d).Star := fun a b => by
  rw [SU1_E, SU1_E, Kpz.CurrentBound.conjTranspose_siteHom,
    Kpz.CurrentBound.conjTranspose_single_one]

lemma SU1_ptr (M : Matrix (β × Fin d) (β × Fin d) ℂ) :
    (SU1 β d).ptr M = auxHom β (Fin d) (ptrS M) :=
  Kpz.CurrentBound.siteU_ptr M

namespace Gate

variable (G : Gate β d)

/-- `Φ` as a linear map. -/
def conjL : Matrix (β × Fin d) (β × Fin d) ℂ →ₗ[ℂ] Matrix (β × Fin d) (β × Fin d) ℂ where
  toFun Z := G.Rᴴ * Z * G.R
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `Λ_O` as a linear functional. -/
def LamL {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) :
    Matrix (β × Fin d) (β × Fin d) ℂ →ₗ[ℂ] ℂ where
  toFun := G.LamO O
  map_add' x y := by simp only [LamO, map_add, Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' c x := by
    simp only [LamO, map_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      RingHom.id_apply]

/-- `Λ_O` as a continuous functional on `EHg`. -/
def LamCL {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) : EHg β d →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((G.LamL O).comp (hsEquiv (m := β × Fin d)).symm.toLinearMap)

lemma LamCL_apply {R : ℕ} (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (M : Matrix (β × Fin d) (β × Fin d) ℂ) : G.LamCL O (hsEquiv M) = G.LamO O M := by
  simp [LamCL, LamL]
  rfl

/-- The coefficient `a_m = ⟨O, 𝒯^G_{I_m} X_m⟩` of lem:column for `m ≥ 0` (normalized trace on
`Alg_{I_m}`): `O` sits on the Lean sites `0, …, R` (manuscript `[-R₀+1, 0]`, `R₀ = R + 1`), the
interval `I_m` is the Lean sites `0, …, R + m + 1`, `O` is extended by the identity, and the bond
operator `X = Σ_t x'_t ⊗ x''_t` sits on `{R+m, R+m+1}` (manuscript `{m, m+1}`). -/
def colCoef (R : ℕ) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) (m : ℕ) : ℂ :=
  ((d : ℂ) ^ (R + 1 + (m + 1)))⁻¹ * trace ((Finite.padR (m + 1) O)ᴴ
    * G.TcU (bondOp (⟨R + m, by omega⟩ : Fin (R + 1 + (m + 1))) ⟨R + m + 1, by omega⟩ x' x''))

/-- **The colligation representation** `a_m = ⟨w, C A^{m-1} B v⟩` (proof of lem:column), `m ≥ 1`. -/
theorem colCoef_eq [Nonempty β] (R : ℕ) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    G.colCoef R O x' x'' (m + 1) = ((d : ℂ) ^ (R + 1) * Fintype.card β)⁻¹
      * G.LamO O (G.Cop (G.Aop^[m + 1] (G.vOf x' x''))) := by
  have h2 := G.pairing_eq R (m + 1) (by omega) O hO x' x''
  have hR : (Fintype.card β : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold colCoef TcU bondOp
  rw [trace_mul_ptrA, ← Kpz.CurrentBound.conjTranspose_siteHom]
  have e : ∀ A B C D : Matrix (β × Cfg d (R + 1 + (m + 1 + 1))) (β × Cfg d (R + 1 + (m + 1 + 1))) ℂ,
      A * (Bᴴ * C * D) = A * Bᴴ * C * D := fun A B C D => by simp only [Matrix.mul_assoc]
  rw [e, h2, pow_add]
  have hdm : (d : ℂ) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hd'
  field_simp

lemma ptrS_vOf {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ)
    (h' : ∑ t, trace (x' t) • x'' t = 0) : ptrS (G.vOf x' x'') = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have h1 : ∀ M : Matrix (β × Fin d) (β × Fin d) ℂ, ptrS M = Kpz.LaxFamily.trRL M := fun _ => rfl
  rw [h1 (G.vOf x' x''), vOf, map_sum]
  simp only [← h1, Kpz.CurrentBound.ptrS_aux_mul_site, Fintype.card_fin]
  have h2 : ∑ t, ((d : ℂ)⁻¹ * trace (x' t)) • ptrS (G.Rᴴ * siteHom β (Fin d) (x'' t) * G.R)
      = (d : ℂ)⁻¹ • Kpz.LaxFamily.trRL
          (G.Rᴴ * siteHom β (Fin d) (∑ t, trace (x' t) • x'' t) * G.R) := by
    rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_smul, h1]
  rw [h2, h', map_zero, Matrix.mul_zero, Matrix.zero_mul, map_zero, smul_zero]

/-- **lem:column for one row of a gate.** Let the fresh maps of `R` and `R^*` have constant
`a ≥ 0` (lem:fresh), let `O` be an operator on the sites `0, …, R` (manuscript `[-R₀+1, 0]`)
whose letter at the last site is traceless (`hO`) and with no one-site part (`hO1`), and let the
bond operator `X = Σ_t x'_t ⊗ x''_t` have vanishing partial traces over both sites. Then for
`|ζ| < 1` the series `Σ_{m ≥ 1} a_m ζ^m` of the coefficients `a_m = colCoef … m` converges and its
sum `g(ζ)` satisfies `|g(ζ)| ≤ 2 a √R ‖O‖ ‖X‖` (normalized Hilbert–Schmidt norms). -/
theorem column [Nonempty β] {a : ℝ} (ha : 0 ≤ a) (hU : FreshC G.R a) (hU' : FreshC G.Rᴴ a)
    (R : ℕ) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) (hO1 : Kpz.CurrentBound.ptrLeft O R = 0)
    {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ)
    (h' : ∑ t, trace (x' t) • x'' t = 0) (h'' : ∑ t, trace (x'' t) • x' t = 0)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => G.colCoef R O x' x'' (m + 1) * ζ ^ (m + 1)) g ∧
      ‖g‖ ≤ 2 * a * Real.sqrt R * Kpz.CurrentBound.nrmA O
        * Kpz.CurrentBound.nrmA (bondOp (0 : Fin 2) 1 x' x'') := by
  set Φ : EHg β d →L[ℂ] EHg β d := toCLg G.conjL with hΦdef
  set P : EHg β d →L[ℂ] EHg β d := toCLg (SU1 β d).ptrL with hPdef
  set Λ : EHg β d →L[ℂ] ℂ := G.LamCL O with hΛdef
  set K : ℝ := Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt ((d : ℝ) ^ R) * Real.sqrt R
    * hn O with hKdef
  set v : EHg β d := hsEquiv (G.vOf x' x'') with hvdef
  have hΦ : ∀ x, ‖Φ x‖ = ‖x‖ := by
    intro x
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    rw [hΦdef, toCLg_apply]
    show hn (G.Rᴴ * M * G.R) = hn M
    rw [Kpz.CurrentBound.hn_mul_unitary_right G.unit_right,
      Kpz.CurrentBound.hn_mul_unitary_left G.unit_right]
  have hPP : ∀ x, P (P x) = P x := by
    intro x
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    rw [hPdef, toCLg_apply, toCLg_apply, MU.ptrL_apply, MU.ptrL_apply, MU.ptr_ptr]
  have hPs : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := by
    intro x y
    obtain ⟨M, rfl⟩ := hsEquiv.surjective x
    obtain ⟨N, rfl⟩ := hsEquiv.surjective y
    rw [hPdef, toCLg_apply, toCLg_apply, inner_hsEquiv, inner_hsEquiv, MU.ptrL_apply,
      MU.ptrL_apply]
    exact (MU.trace_conjTranspose_ptr _ SU1_star M N).symm
  have hK : 0 ≤ K := mul_nonneg (by positivity) (hn_nonneg _)
  have hΛ : ∀ z, ‖Λ z‖ ≤ K * ‖z‖ := by
    intro z
    obtain ⟨M, rfl⟩ := hsEquiv.surjective z
    rw [hΛdef, LamCL_apply]
    exact G.lam_bound ha hU' O hO1 M
  have hv : P v = 0 := by
    rw [hPdef, hvdef, toCLg_apply, MU.ptrL_apply, SU1_ptr, G.ptrS_vOf x' x'' h', map_zero,
      map_zero]
  obtain ⟨g, hg, hgb⟩ := Kpz.CurrentBound.colligation Φ P hΦ hPP hPs Λ hK hΛ v hv hζ
  have hiter : ∀ k, (P ∘L Φ)^[k] v = hsEquiv (G.Aop^[k] (G.vOf x' x'')) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        ContinuousLinearMap.comp_apply, hΦdef, hPdef, toCLg_apply, toCLg_apply, MU.ptrL_apply,
        SU1_ptr]
      rfl
  set c : ℂ := ((d : ℂ) ^ (R + 1) * Fintype.card β)⁻¹ with hc
  refine ⟨c * g, ?_, ?_⟩
  · refine (hg.mul_left c).congr_fun fun m => ?_
    rw [G.colCoef_eq R O hO x' x'' m, hiter, hΦdef, hPdef, toCLg_apply, toCLg_apply,
      MU.ptrL_apply, ← map_sub, hΛdef, LamCL_apply]
    change _ = c * (ζ ^ (m + 1) * G.LamO O (G.Rᴴ * (G.Aop^[m + 1] (G.vOf x' x'')) * G.R
      - (SU1 β d).ptr (G.Rᴴ * (G.Aop^[m + 1] (G.vOf x' x'')) * G.R)))
    rw [SU1_ptr]
    unfold Cop
    ring
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hRg : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
    have hcn : ‖c‖ = ((d : ℝ) ^ (R + 1) * Fintype.card β)⁻¹ := by
      rw [hc, show ((d : ℂ) ^ (R + 1) * Fintype.card β)⁻¹
          = ((((d : ℝ) ^ (R + 1) * Fintype.card β)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    set X := bondOp (0 : Fin 2) 1 x' x'' with hX
    have hX2 : hn X ^ 2 = (∑ t, ∑ t', trace ((x'' t)ᴴ * x'' t') * trace ((x' t)ᴴ * x' t')).re := by
      rw [hn_sq, hX, bondOp, Kpz.CurrentBound.gram_loc_loc (by decide : (0 : Fin 2) ≠ 1)]
      have e1 : (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (d : ℂ) ^ 2 = 1 := by
        have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
        field_simp
      rw [e1, one_mul]
      exact congrArg Complex.re
        (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => mul_comm _ _)
    have hXn : hn X = d * Kpz.CurrentBound.nrmA X := by
      rw [Kpz.CurrentBound.nrmA_eq, Real.sqrt_sq hd0.le]
      field_simp
    have hvn : ‖v‖ ≤ Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt d
        * Kpz.CurrentBound.nrmA X := by
      have h := G.hn_vOf_sq hU x' x'' h''
      rw [← hX2, hXn] at h
      have hnX : 0 ≤ Kpz.CurrentBound.nrmA X := Real.sqrt_nonneg _
      have hrhs : (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt d
          * Kpz.CurrentBound.nrmA X) ^ 2
          = a * ((Fintype.card β : ℝ) / d) * (d * Kpz.CurrentBound.nrmA X) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hRg.le, Real.sq_sqrt hd0.le]
        field_simp
      exact (pow_le_pow_iff_left₀ (hn_nonneg _) (by positivity) two_ne_zero).mp
        (h.trans hrhs.symm.le)
    have hnO : hn O = Kpz.CurrentBound.nrmA O * (Real.sqrt ((d : ℝ) ^ R) * Real.sqrt d) := by
      rw [Kpz.CurrentBound.nrmA_eq, pow_succ, Real.sqrt_mul (by positivity)]
      have : 0 < Real.sqrt ((d : ℝ) ^ R) * Real.sqrt d := by positivity
      field_simp
    have hα := Real.sq_sqrt ha
    have hRr := Real.sq_sqrt (le_of_lt hRg)
    have hdR := Real.sq_sqrt (le_of_lt (pow_pos hd0 R))
    have hdd := Real.sq_sqrt (le_of_lt hd0)
    have hnX : 0 ≤ Kpz.CurrentBound.nrmA X := Real.sqrt_nonneg _
    have hnO0 : 0 ≤ Kpz.CurrentBound.nrmA O := Real.sqrt_nonneg _
    calc ‖c * g‖ = ‖c‖ * ‖g‖ := norm_mul _ _
      _ ≤ ‖c‖ * (2 * K * ‖v‖) := mul_le_mul_of_nonneg_left hgb (norm_nonneg _)
      _ ≤ ‖c‖ * (2 * K * (Real.sqrt a * Real.sqrt (Fintype.card β) * Real.sqrt d
          * Kpz.CurrentBound.nrmA X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn (by positivity))
            (norm_nonneg _)
      _ = 2 * a * Real.sqrt R * Kpz.CurrentBound.nrmA O * Kpz.CurrentBound.nrmA X := by
        rw [hcn, hKdef, hnO, pow_succ]
        generalize Real.sqrt a = A at hα ⊢
        generalize Real.sqrt (Fintype.card β : ℝ) = G at hRr ⊢
        generalize Real.sqrt ((d : ℝ) ^ R) = E at hdR ⊢
        generalize Real.sqrt (d : ℝ) = F at hdd ⊢
        rw [← hα, ← hRr, ← hdR, ← hdd]
        have h1 : E ≠ 0 := by rintro rfl; simp at hdR; exact absurd hdR (pow_pos hd0 R).ne
        have h2 : F ≠ 0 := by rintro rfl; simp at hdd; exact absurd hdd hd0.ne
        have h3 : G ≠ 0 := by rintro rfl; simp at hRr; exact absurd hRr hRg.ne
        field_simp

end Gate

end Main

end Kpz.Rows
