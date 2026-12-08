import Kpz.Rows.Base

/-!
# Finite rows of an arbitrary unitary gate and their transfer-matrix form

thm:lax-family uses the rows of Part I (eq:row-def) for the gate
`R_s(u) = (u + iZ_s)/√(u² + W_s)` of a two-eigenvalue Lax family (def:lax-family (R1))
on `Aux_s ⊗ V`, with `Aux_s` an arbitrary irreducible representation. The finite-volume
part of lem:row-basic uses only the unitarity and the locality of the gates
(proof of thm:lax-family). This file therefore works with an arbitrary unitary gate
`G` on `ℂ^α ⊗ ℂ^d` (`Gate α d`).

* `thA j`: the algebra embedding of `Aux ⊗ ℂ^d` into `Aux ⊗ (ℂ^d)^{⊗r}`, the site factor going to
  site `j`; `thA_aux`, `thA_site`, `thA_conjTranspose`.
* `G.Rg j = R_j` (the gate at site `j`), `G.Ug = R_{r-1} ⋯ R_0` (eq:telescoping, larger `j` to the
  left), unitary.
* `G.Phi M Yi Yo = τ_site((1 ⊗ Yo) R^*(M ⊗ Yi)R)`, the one-site transfer map on `End(Aux)`, and
  `G.chn`, the composition of these maps over the sites of an interval (right end first).
* `G.bridge`: **the transfer-matrix form of a finite row**,
  `Tr((1 ⊗ ⊗_j Yo_j) U^*(M ⊗ ⊗_j Yi_j) U) = d^r Tr(chn M)`.
* `G.TcU Y = τ_A(U^*(1 ⊗ Y)U)` (the finite channel of lem:row-basic(iv)) and `G.TcA` (its adjoint,
  lem:row-basic(v)); both are contractions for the normalized Hilbert–Schmidt norm
  (`nrmA_TcU_le`, `nrmA_TcA_le`), and `trace_TcU_adj` is the adjoint relation.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

/-- A unitary gate on `Aux ⊗ ℂ^d` with `Aux = ℂ^α` (for a Lax family: `R_s(u)`, def:lax-family
(R1)). -/
structure Gate (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) where
  R : Matrix (α × Fin d) (α × Fin d) ℂ
  unit_left : Rᴴ * R = 1
  unit_right : R * Rᴴ = 1

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

/-! ### The embedding of the one-site algebra at site `j` -/

/-- `thA j`: `Aux ⊗ ℂ^d → Aux ⊗ (ℂ^d)^{⊗r}`, the site factor going to site `j`. -/
def thF (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
  fun p p' => if p'.2 = Function.update p.2 j (p'.2 j) then X (p.1, p.2 j) (p'.1, p'.2 j) else 0

lemma thF_add (j : Fin r) (X X' : Matrix (α × Fin d) (α × Fin d) ℂ) :
    thF j (X + X') = thF j X + thF j X' := by
  ext p p'; simp only [thF, Matrix.add_apply]; split_ifs <;> simp

lemma thF_smul (j : Fin r) (c : ℂ) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    thF j (c • X) = c • thF j X := by
  ext p p'; simp only [thF, Matrix.smul_apply]; split_ifs <;> simp

lemma thF_one (j : Fin r) : thF j (1 : Matrix (α × Fin d) (α × Fin d) ℂ) = 1 := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [thF, Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x'
  · subst hx; simp
  · have : ¬ (a = a' ∧ x = x') := fun h => hx h.2
    rw [if_neg this]
    split_ifs with h1 h2
    · exfalso; apply hx; rw [h1, ← h2.2]; simp
    · rfl
    · rfl

lemma thF_mul (j : Fin r) (X X' : Matrix (α × Fin d) (α × Fin d) ℂ) :
    thF j (X * X') = thF j X * thF j X' := by
  ext ⟨a, x⟩ ⟨a'', x''⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ a' : α, ∑ x' : Cfg d r, thF j X (a, x) (a', x') * thF j X' (a', x') (a'', x'')
      = ∑ c : Fin d, X (a, x j) (a', c) * thF j X' (a', Function.update x j c) (a'', x'') := by
    intro a'
    have := sum_update x j (fun x' c => X (a, x j) (a', c) * thF j X' (a', x') (a'', x''))
    rw [← this]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [thF]
    split_ifs <;> simp
  simp_rw [h1]
  simp only [thF, Function.update_idem, Function.update_self, Matrix.mul_apply,
    Fintype.sum_prod_type]
  split_ifs with h
  · rfl
  · simp

/-- `thA j` as an algebra homomorphism. -/
def thA (j : Fin r) : Matrix (α × Fin d) (α × Fin d) ℂ →ₐ[ℂ] Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
  AlgHom.ofLinearMap
    { toFun := thF j, map_add' := thF_add j, map_smul' := thF_smul j }
    (thF_one j) (thF_mul j)

lemma thA_apply (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) : thA j X = thF j X := rfl

lemma thA_aux (j : Fin r) (M : Matrix α α ℂ) :
    thA j (auxHom α (Fin d) M) = auxHom α (Cfg d r) M := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [thA_apply, thF, auxHom_apply, kronecker_apply, Matrix.one_apply]
  by_cases hx : x = x'
  · subst hx; simp
  · rw [if_neg hx]
    split_ifs with h1 h2
    · exfalso; apply hx; rw [h1, ← h2]; simp
    · simp
    · simp

lemma thA_site (j : Fin r) (Y : Matrix (Fin d) (Fin d) ℂ) :
    thA j (siteHom α (Fin d) Y) = siteHom α (Cfg d r) (loc j Y) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [thA_apply, thF, siteHom_apply, kronecker_apply, Matrix.one_apply, loc]
  split_ifs <;> simp

lemma thA_conjTranspose (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    thA j Xᴴ = (thA j X)ᴴ := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [thA_apply, thF, conjTranspose_apply]
  by_cases h : x' = Function.update x j (x' j)
  · rw [if_pos h, if_pos ((update_eq_iff x x' j).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((update_eq_iff x x' j).2 h'))]; simp

/-- `single (a,x) (a',x') 1 = (single a a' 1) ⊗ (single x x' 1)`. -/
lemma single_prod (a a' : α) (x x' : Fin d) :
    Matrix.single (a, x) (a', x') (1 : ℂ)
      = auxHom α (Fin d) (Matrix.single a a' 1) * siteHom α (Fin d) (Matrix.single x x' 1) := by
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨b, y⟩ ⟨b', y'⟩
  simp only [kronecker_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> by_cases h3 : x = y <;> by_cases h4 : x' = y' <;>
    simp [h1, h2, h3, h4]

/-- A site operator commutes with every operator placed at a site where it acts trivially. -/
lemma commute_siteHom_thA {j : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : ∀ a b, Y * loc j (eu a b) = loc j (eu a b) * Y) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    Commute (siteHom α (Cfg d r) Y) (thA j X) := by
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  refine Commute.sum_right _ _ _ fun p _ => ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun p' _ => ?_
  rw [show Matrix.single p p' (X p p') = X p p' • Matrix.single p p' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  refine Commute.smul_right ?_ _
  rw [show p = (p.1, p.2) from rfl, show p' = (p'.1, p'.2) from rfl, single_prod, map_mul,
    thA_aux, thA_site]
  refine Commute.mul_right (aux_site_comm _ _).symm ?_
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  exact congrArg _ (hY p.2 p'.2)

/-- The site matrix units at site `j` of `Aux ⊗ (ℂ^d)^{⊗r}`. -/
def SU (α : Type) [Fintype α] [DecidableEq α] (j : Fin r) :
    MU (Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (Fin d) :=
  (siteMU j).map (siteHom α (Cfg d r))

lemma SU_E (j : Fin r) (a b : Fin d) :
    (SU α j).E a b = siteHom α (Cfg d r) (loc j (eu a b)) := rfl

/-- The site matrix units of `Aux ⊗ ℂ^d`. -/
def SU1 (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :
    MU (Matrix (α × Fin d) (α × Fin d) ℂ) (Fin d) :=
  (stdMU (Fin d)).map (siteHom α (Fin d))

lemma SU1_E (a b : Fin d) : (SU1 α d).E a b = siteHom α (Fin d) (Matrix.single a b 1) := rfl

lemma SU_comm_of {j : Fin r} {x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (h : ∀ a b, Commute (siteHom α (Cfg d r) (loc j (eu a b))) x) : (SU α j).Comm x := by
  intro a b; rw [SU_E]; exact (h a b).eq.symm

namespace Gate

variable (G : Gate α d)

/-! ### Gates and gate products -/

/-- `R_j`, the gate acting on the auxiliary space and site `j`. -/
def Rg (j : Fin r) : Matrix (α × Cfg d r) (α × Cfg d r) ℂ := thA j G.R

lemma Rg_unitary (j : Fin r) : (G.Rg j)ᴴ * G.Rg j = 1 ∧ G.Rg j * (G.Rg j)ᴴ = 1 := by
  unfold Rg
  rw [← thA_conjTranspose, ← map_mul, ← map_mul, G.unit_left, G.unit_right, map_one]
  exact ⟨rfl, rfl⟩

lemma commute_siteHom_Rg {j : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : ∀ a b, Y * loc j (eu a b) = loc j (eu a b) * Y) :
    Commute (siteHom α (Cfg d r) Y) (G.Rg j) ∧ Commute (siteHom α (Cfg d r) Y) (G.Rg j)ᴴ := by
  refine ⟨commute_siteHom_thA hY _, ?_⟩
  unfold Rg; rw [← thA_conjTranspose]; exact commute_siteHom_thA hY _

/-- The one-site transfer map `Φ(M; Yi, Yo) = τ_site((1 ⊗ Yo) R^*(M ⊗ Yi)R)` on `End(Aux)`. -/
def Phi (M : Matrix α α ℂ) (Yi Yo : Matrix (Fin d) (Fin d) ℂ) : Matrix α α ℂ :=
  ptrS (siteHom α (Fin d) Yo * (G.Rᴴ * (auxHom α (Fin d) M * siteHom α (Fin d) Yi) * G.R))

/-- Processing the gate at `j` and pairing the site-`j` output. -/
lemma ptr_gate (j : Fin r) (M : Matrix α α ℂ) (Yi Yo : Matrix (Fin d) (Fin d) ℂ) :
    (SU α j).ptr (siteHom α (Cfg d r) (loc j Yo)
      * ((G.Rg j)ᴴ * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (loc j Yi)) * G.Rg j))
      = auxHom α (Cfg d r) (G.Phi M Yi Yo) := by
  have e : siteHom α (Cfg d r) (loc j Yo)
      * ((G.Rg j)ᴴ * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (loc j Yi)) * G.Rg j)
      = thA j (siteHom α (Fin d) Yo
        * (G.Rᴴ * (auxHom α (Fin d) M * siteHom α (Fin d) Yi) * G.R)) := by
    simp only [map_mul, thA_conjTranspose, thA_aux, thA_site, Rg]
  rw [e, ptr_congr (U' := (SU1 α d).map (thA j)) (fun a b => by
      rw [MU.map_E, SU1_E, thA_site, SU_E]; rfl),
    MU.ptr_map, SU1, siteU_ptr, thA_aux]
  rfl

/-- `U_{<k} = R_{k-1} ⋯ R_0` (sites `j < k`, larger `j` to the left). -/
def Uk : ℕ → Matrix (α × Cfg d r) (α × Cfg d r) ℂ
  | 0 => 1
  | k + 1 => if h : k < r then G.Rg ⟨k, h⟩ * Uk k else Uk k

/-- `U_I = R_{r-1} ⋯ R_0` (eq:telescoping). -/
def Ug : Matrix (α × Cfg d r) (α × Cfg d r) ℂ := ((lI r).map G.Rg).prod

lemma Uk_succ {k : ℕ} (hk : k < r) : G.Uk (k + 1) = G.Rg ⟨k, hk⟩ * G.Uk k (r := r) := by
  show (if h : k < r then _ else _) = _; rw [dif_pos hk]

lemma Uk_eq_Ug : G.Uk r = G.Ug (r := r) := by
  let g : ℕ → Matrix (α × Cfg d r) (α × Cfg d r) ℂ := fun i => if h : i < r then G.Rg ⟨i, h⟩ else 1
  have h1 : ∀ k, k ≤ r → G.Uk k = (((List.range k).reverse.map g).prod) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [G.Uk_succ (by omega), ih (by omega), List.range_succ, List.reverse_append]
      simp [g, dif_pos (show k < r by omega)]
  have h2 : (List.finRange r).map G.Rg = (List.range r).map g := by
    have hrange : (List.finRange r).map Fin.val = List.range r := by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp
    rw [← hrange, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [g, dif_pos j.isLt]
  rw [h1 r le_rfl, Ug, lI, List.map_reverse, List.map_reverse, h2]

lemma Uk_unitary : ∀ k : ℕ,
    (G.Uk k (r := r))ᴴ * G.Uk k = 1 ∧ G.Uk k (r := r) * (G.Uk k)ᴴ = 1
  | 0 => by simp [Uk]
  | k + 1 => by
    by_cases hk : k < r
    · rw [G.Uk_succ hk]
      obtain ⟨h1, h2⟩ := Uk_unitary k
      obtain ⟨g1, g2⟩ := G.Rg_unitary ⟨k, hk⟩
      rw [conjTranspose_mul]
      constructor
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G.Rg ⟨k, hk⟩)ᴴ, g1, Matrix.one_mul, h1]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G.Uk k), h2, Matrix.one_mul, g2]
    · show (if h : k < r then _ else _)ᴴ * (if h : k < r then _ else _) = 1 ∧
        (if h : k < r then _ else _) * (if h : k < r then _ else _)ᴴ = 1
      rw [dif_neg hk]; exact Uk_unitary k

lemma Ug_unitary : (G.Ug (r := r))ᴴ * G.Ug = 1 ∧ G.Ug (r := r) * (G.Ug)ᴴ = 1 := by
  rw [← Uk_eq_Ug]; exact G.Uk_unitary r

lemma commute_Uk {x : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} : ∀ k : ℕ,
    (∀ i : Fin r, (i : ℕ) < k → Commute x (G.Rg i) ∧ Commute x (G.Rg i)ᴴ) →
    Commute x (G.Uk k) ∧ Commute x (G.Uk k)ᴴ
  | 0, _ => by simp [Uk]
  | k + 1, h => by
    have ih := commute_Uk k (fun i hi => h i (by omega))
    by_cases hk : k < r
    · rw [G.Uk_succ hk, conjTranspose_mul]
      have hR := h ⟨k, hk⟩ (by simp)
      exact ⟨hR.1.mul_right ih.1, ih.2.mul_right hR.2⟩
    · show Commute x (if h : k < r then _ else _) ∧ Commute x (if h : k < r then _ else _)ᴴ
      rw [dif_neg hk]; exact ih

lemma commute_loc_Uk {k : ℕ} (hk : k < r) (o : Matrix (Fin d) (Fin d) ℂ) :
    Commute (siteHom α (Cfg d r) (loc ⟨k, hk⟩ o)) (G.Uk k) ∧
      Commute (siteHom α (Cfg d r) (loc ⟨k, hk⟩ o)) (G.Uk k)ᴴ := by
  refine G.commute_Uk k fun i hi => G.commute_siteHom_Rg (fun a b => ?_)
  exact loc_comm (fun h => by rw [← h] at hi; simp at hi) _ _

/-- `U_I = R_1 R_0` on two sites. -/
lemma Ug_two : G.Ug (r := 2) = G.Rg 1 * G.Rg 0 := by
  simp [Ug, lI, List.finRange_succ]

/-- `U_I = R_0` on one site. -/
lemma Ug_one : G.Ug (r := 1) = G.Rg 0 := by
  simp [Ug, lI, List.finRange_succ]

/-! ### The chain of transfer maps -/

/-- `chn Ai Ao a k M = Φ_a(Φ_{a+1}(⋯ Φ_{a+k-1}(M)))` with `Φ_x = Phi · (Ai x) (Ao x)`: the
transfer maps of the sites `a, …, a+k-1`, the right end applied first. -/
def chn (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) :
    ℕ → Matrix α α ℂ → Matrix α α ℂ
  | 0, M => M
  | k + 1, M => chn Ai Ao a k (G.Phi M (Ai (a + k)) (Ao (a + k)))

lemma commute_siteHom_tpv_rk [NeZero d] (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k < r)
    (o : Matrix (Fin d) (Fin d) ℂ) :
    Commute (siteHom α (Cfg d r) (loc ⟨k, hk⟩ o)) (siteHom α (Cfg d r) (tpv (rk k gs))) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, (loc_commute_tpv_rk gs hk o).eq]

set_option maxHeartbeats 600000 in
/-- **Transfer-matrix form of a finite row**, processed up to site `k`. -/
theorem bridge_k [NeZero d] (gi go : Fin r → Matrix (Fin d) (Fin d) ℂ) : ∀ k, k ≤ r →
    ∀ M : Matrix α α ℂ,
    trace (siteHom α (Cfg d r) (tpv (rk k go)) * (G.Uk k)ᴴ
      * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (tpv (rk k gi)))
      * G.Uk k)
      = (d : ℂ) ^ r * trace (G.chn (ext1 gi) (ext1 go) 0 k M) := by
  intro k
  induction k with
  | zero =>
    intro _ M
    simp only [tpv_rk_zero, map_one, Uk, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, chn,
      trace_auxHom, Fintype.card_fun, Fintype.card_fin]
    push_cast; ring
  | succ k ih =>
    intro hk M
    have hkr : k < r := hk
    obtain ⟨j, hj⟩ : ∃ j : Fin r, j = ⟨k, hkr⟩ := ⟨_, rfl⟩
    rw [G.Uk_succ hkr, tpv_rk_succ go hkr, tpv_rk_succ gi hkr, map_mul, map_mul,
      conjTranspose_mul]
    rw [← hj]
    obtain ⟨P, hP⟩ : ∃ P, P = siteHom α (Cfg d r) (tpv (rk k go)) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = siteHom α (Cfg d r) (tpv (rk k gi)) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U, U = G.Uk k (r := r) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = G.Rg j := ⟨_, rfl⟩
    obtain ⟨Lo, hLo⟩ : ∃ Lo, Lo = siteHom α (Cfg d r) (loc j (go j)) := ⟨_, rfl⟩
    obtain ⟨Li, hLi⟩ : ∃ Li, Li = siteHom α (Cfg d r) (loc j (gi j)) := ⟨_, rfl⟩
    obtain ⟨Ma, hMa⟩ : ∃ Ma, Ma = auxHom α (Cfg d r) M := ⟨_, rfl⟩
    rw [← hP, ← hK, ← hU, ← hR, ← hLo, ← hLi, ← hMa]
    have c1 : Commute K R := by
      rw [hK, hR, hj]
      exact (G.commute_siteHom_Rg (fun a b => (loc_commute_tpv_rk gi hkr (eu a b)).eq.symm)).1
    have c2 : Commute Lo P := by rw [hLo, hP, hj]; exact commute_siteHom_tpv_rk go hkr _
    have c3 : Commute Lo Uᴴ := by rw [hLo, hU, hj]; exact (G.commute_loc_Uk hkr _).2
    have h1 : Rᴴ * (Ma * (Li * K)) * R = (Rᴴ * (Ma * Li) * R) * K := by
      simp only [Matrix.mul_assoc]; rw [c1.eq]
    have h2 : Lo * P * Uᴴ = P * Uᴴ * Lo := by
      rw [c2.eq, Matrix.mul_assoc, c3.eq, Matrix.mul_assoc]
    have e : Lo * P * (Uᴴ * Rᴴ) * (Ma * (Li * K)) * (R * U)
        = (P * Uᴴ) * (Lo * (Rᴴ * (Ma * Li) * R)) * (K * U) := by
      calc Lo * P * (Uᴴ * Rᴴ) * (Ma * (Li * K)) * (R * U)
          = (Lo * P * Uᴴ) * (Rᴴ * (Ma * (Li * K)) * R) * U := by simp only [Matrix.mul_assoc]
        _ = (P * Uᴴ * Lo) * ((Rᴴ * (Ma * Li) * R) * K) * U := by rw [h1, h2]
        _ = (P * Uᴴ) * (Lo * (Rᴴ * (Ma * Li) * R)) * (K * U) := by simp only [Matrix.mul_assoc]
    rw [e]
    have hA : (SU α j).Comm (P * Uᴴ) := by
      rw [hj]
      refine SU_comm_of fun a b => ?_
      rw [hP, hU]
      exact (commute_siteHom_tpv_rk go hkr _).mul_right (G.commute_loc_Uk hkr _).2
    have hB : (SU α j).Comm (K * U) := by
      rw [hj]
      refine SU_comm_of fun a b => ?_
      rw [hK, hU]
      exact (commute_siteHom_tpv_rk gi hkr _).mul_right (G.commute_loc_Uk hkr _).1
    rw [← (SU α j).trace_ptr, (SU α j).ptr_mul_right hB, (SU α j).ptr_mul_left hA, hLo, hR, hMa,
      hLi, G.ptr_gate]
    specialize ih (by omega) (G.Phi M (gi j) (go j))
    rw [← hP, ← hK, ← hU] at ih
    have e2 : P * Uᴴ * auxHom α (Cfg d r) (G.Phi M (gi j) (go j)) * (K * U)
        = P * Uᴴ * (auxHom α (Cfg d r) (G.Phi M (gi j) (go j)) * K) * U := by
      simp only [Matrix.mul_assoc]
    rw [e2, ih]
    apply congrArg (fun z : Matrix α α ℂ => (d : ℂ) ^ r * trace z)
    show G.chn (ext1 gi) (ext1 go) 0 k _ = G.chn (ext1 gi) (ext1 go) 0 k _
    rw [ext1_nat gi k hkr, ext1_nat go k hkr, hj]

/-! ### Properties of the one-site transfer map -/

/-- The normalized trace `τ_A` on `End(Aux)`. -/
def tauA (M : Matrix α α ℂ) : ℂ := (Fintype.card α : ℂ)⁻¹ * trace M

lemma tauA_smul (c : ℂ) (M : Matrix α α ℂ) : tauA (c • M) = c * tauA M := by
  unfold tauA; rw [trace_smul, smul_eq_mul]; ring

lemma tauA_add (M M' : Matrix α α ℂ) : tauA (M + M') = tauA M + tauA M' := by
  unfold tauA; rw [trace_add]; ring

lemma tauA_sub (M M' : Matrix α α ℂ) : tauA (M - M') = tauA M - tauA M' := by
  unfold tauA; rw [trace_sub]; ring

lemma tauA_one [Nonempty α] : tauA (1 : Matrix α α ℂ) = 1 := by
  unfold tauA; rw [trace_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- `Φ(1; 1, Yo) = τ(Yo) 1`: unitality (`R^*R = 1`). -/
lemma Phi_one_one (Yo : Matrix (Fin d) (Fin d) ℂ) :
    G.Phi 1 1 Yo = ((d : ℂ)⁻¹ * trace Yo) • 1 := by
  unfold Phi
  rw [map_one, map_one, Matrix.one_mul, Matrix.mul_one, G.unit_left, Matrix.mul_one,
    ptrS_siteHom, Fintype.card_fin]

lemma Phi_one [NeZero d] : G.Phi 1 1 1 = (1 : Matrix α α ℂ) := by
  rw [Phi_one_one, trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), one_smul]

/-- `τ_A Φ(M; Yi, 1) = τ(Yi) τ_A(M)`: trace preservation. -/
lemma tauA_Phi (M : Matrix α α ℂ) (Yi : Matrix (Fin d) (Fin d) ℂ) :
    tauA (G.Phi M Yi 1) = ((d : ℂ)⁻¹ * trace Yi) * tauA M := by
  unfold tauA Phi
  rw [map_one, Matrix.one_mul, trace_ptrS, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    G.unit_right, Matrix.one_mul, auxHom_apply, siteHom_apply, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, trace_kronecker]
  simp only [Fintype.card_fin]
  ring

lemma tauA_Phi_one [NeZero d] (M : Matrix α α ℂ) : tauA (G.Phi M 1 1) = tauA M := by
  rw [tauA_Phi, trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), one_mul]

lemma Phi_add (M M' : Matrix α α ℂ) (Yi Yo : Matrix (Fin d) (Fin d) ℂ) :
    G.Phi (M + M') Yi Yo = G.Phi M Yi Yo + G.Phi M' Yi Yo := by
  unfold Phi
  rw [map_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add]
  ext i i'; simp only [ptrS, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

lemma Phi_smul (x : ℂ) (M : Matrix α α ℂ) (Yi Yo : Matrix (Fin d) (Fin d) ℂ) :
    G.Phi (x • M) Yi Yo = x • G.Phi M Yi Yo := by
  unfold Phi
  rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  ext i i'; simp only [ptrS, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

/-! ### Properties of chains -/

lemma chn_succ_left (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) : ∀ (k : ℕ) (a : ℤ)
    (M : Matrix α α ℂ), G.chn Ai Ao a (k + 1) M = G.Phi (G.chn Ai Ao (a + 1) k M) (Ai a) (Ao a)
  | 0, a, M => by
    show G.Phi M (Ai (a + ((0 : ℕ) : ℤ))) (Ao (a + ((0 : ℕ) : ℤ))) = _
    rw [Nat.cast_zero, add_zero]; rfl
  | k + 1, a, M => by
    rw [chn, chn_succ_left Ai Ao k a, chn]
    have e : a + ((k + 1 : ℕ) : ℤ) = a + 1 + (k : ℤ) := by push_cast; ring
    rw [e]

lemma chn_shift (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (n : ℤ) : ∀ (k : ℕ) (a : ℤ)
    (M : Matrix α α ℂ),
    G.chn (fun x => Ai (x - n)) (fun x => Ao (x - n)) (a + n) k M = G.chn Ai Ao a k M
  | 0, a, M => rfl
  | k + 1, a, M => by
    rw [chn, chn, chn_shift Ai Ao n k a]
    rw [show a + n + (k : ℤ) - n = a + k by ring]

lemma chn_add (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) : ∀ (k : ℕ)
    (M M' : Matrix α α ℂ), G.chn Ai Ao a k (M + M') = G.chn Ai Ao a k M + G.chn Ai Ao a k M'
  | 0, M, M' => rfl
  | k + 1, M, M' => by rw [chn, chn, chn, Phi_add, chn_add Ai Ao a k]

lemma chn_smul (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (x : ℂ) : ∀ (k : ℕ)
    (M : Matrix α α ℂ), G.chn Ai Ao a k (x • M) = x • G.chn Ai Ao a k M
  | 0, M => rfl
  | k + 1, M => by rw [chn, chn, Phi_smul, chn_smul Ai Ao a x k]

/-- Adding a site with trivial letters on the right does not change the chain started at `1`. -/
lemma chn_ext_right [NeZero d] (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (k : ℕ)
    (hi : Ai (a + k) = 1) (ho : Ao (a + k) = 1) :
    G.chn Ai Ao a (k + 1) 1 = G.chn Ai Ao a k 1 := by
  rw [chn, hi, ho, Phi_one]

/-- Adding a site with trivial letters on the left does not change `τ_A` of the chain. -/
lemma tauA_chn_ext_left [NeZero d] (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (k : ℕ)
    (M : Matrix α α ℂ) (hi : Ai (a - 1) = 1) (ho : Ao (a - 1) = 1) :
    tauA (G.chn Ai Ao (a - 1) (k + 1) M) = tauA (G.chn Ai Ao a k M) := by
  rw [chn_succ_left, hi, ho, tauA_Phi_one, sub_add_cancel]

lemma chn_sub (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (k : ℕ) (M M' : Matrix α α ℂ) :
    G.chn Ai Ao a k (M - M') = G.chn Ai Ao a k M - G.chn Ai Ao a k M' := by
  rw [sub_eq_add_neg, G.chn_add, ← neg_one_smul ℂ M', G.chn_smul, neg_one_smul, ← sub_eq_add_neg]

lemma chn_congr {Ai Ai' Ao Ao' : ℤ → Matrix (Fin d) (Fin d) ℂ} (a : ℤ) :
    ∀ (k : ℕ) (M : Matrix α α ℂ),
    (∀ j : ℕ, j < k → Ai (a + j) = Ai' (a + j)) → (∀ j : ℕ, j < k → Ao (a + j) = Ao' (a + j)) →
    G.chn Ai Ao a k M = G.chn Ai' Ao' a k M
  | 0, M, _, _ => rfl
  | k + 1, M, hi, ho => by
    show G.chn Ai Ao a k (G.Phi M (Ai (a + k)) (Ao (a + k)))
      = G.chn Ai' Ao' a k (G.Phi M (Ai' (a + k)) (Ao' (a + k)))
    rw [hi k (by omega), ho k (by omega)]
    exact chn_congr a k _ (fun j hj => hi j (by omega)) (fun j hj => ho j (by omega))

lemma chn_append (Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (k1 : ℕ) :
    ∀ (k2 : ℕ) (M : Matrix α α ℂ),
    G.chn Ai Ao a (k1 + k2) M = G.chn Ai Ao a k1 (G.chn Ai Ao (a + k1) k2 M)
  | 0, M => rfl
  | k2 + 1, M => by
    show G.chn Ai Ao a (k1 + k2)
        (G.Phi M (Ai (a + ((k1 + k2 : ℕ) : ℤ))) (Ao (a + ((k1 + k2 : ℕ) : ℤ))))
      = G.chn Ai Ao a k1 (G.chn Ai Ao (a + k1) k2
        (G.Phi M (Ai (a + k1 + k2)) (Ao (a + k1 + k2))))
    rw [chn_append Ai Ao a k1 k2]
    have e : a + ((k1 + k2 : ℕ) : ℤ) = a + k1 + k2 := by push_cast; ring
    rw [e]

/-- A chain with trivial input letters and the unit boundary: the product of the normalized
traces of the output letters. -/
lemma chn_one_one {Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ} (a : ℤ) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → Ai (a + j) = 1) →
    G.chn Ai Ao a k 1 = (∏ j ∈ Finset.range k, ((d : ℂ)⁻¹ * trace (Ao (a + j)))) • 1
  | 0, _ => by show (1 : Matrix α α ℂ) = _; simp
  | k + 1, hi => by
    show G.chn Ai Ao a k (G.Phi 1 (Ai (a + k)) (Ao (a + k))) = _
    rw [hi k (by omega), G.Phi_one_one, G.chn_smul, chn_one_one a k (fun j hj => hi j (by omega)),
      smul_smul, Finset.prod_range_succ, mul_comm]

/-! ### Finite channels -/

/-- `τ_A(U^*(M ⊗ Y)U)`: the finite row with an auxiliary boundary operator `M`. -/
def Tb (M : Matrix α α ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA ((G.Ug)ᴴ * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) Y) * G.Ug)

/-- The finite channel `𝒯_I Y = τ_A(U_I^*(1 ⊗ Y)U_I)` (lem:row-basic(iv)). -/
def TcU (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA ((G.Ug)ᴴ * siteHom α (Cfg d r) Y * G.Ug)

/-- The adjoint finite channel `τ_A(U_I(1 ⊗ Y)U_I^*)` (lem:row-basic(v)). -/
def TcA (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ptrA (G.Ug * siteHom α (Cfg d r) Y * (G.Ug)ᴴ)

lemma TcU_eq_Tb (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcU Y = G.Tb 1 Y := by
  unfold TcU Tb; rw [map_one, Matrix.one_mul]

set_option maxHeartbeats 600000 in
/-- **Transfer-matrix form of a finite row** (all `r` sites processed). -/
theorem bridge [NeZero d] (gi go : Fin r → Matrix (Fin d) (Fin d) ℂ) (M : Matrix α α ℂ) :
    trace (siteHom α (Cfg d r) (tpv go) * (G.Ug)ᴴ
      * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (tpv gi)) * G.Ug)
      = (d : ℂ) ^ r * trace (G.chn (ext1 gi) (ext1 go) 0 r M) := by
  have h := G.bridge_k gi go r le_rfl M
  rwa [rk_self, rk_self, Uk_eq_Ug] at h

/-- The word coefficients of a finite row with boundary `M` are `τ_A` of a chain. -/
theorem cf_Tb [NeZero d] [Nonempty α] (M : Matrix α α ℂ) (gi : Fin r → Matrix (Fin d) (Fin d) ℂ)
    (v' : Fin r → Lt d) :
    cf v' (G.Tb M (tpv gi)) = tauA (G.chn (ext1 gi) (ext1 fun j => (fL (v' j))ᴴ) 0 r M) := by
  unfold cf Tb tauA
  rw [trace_mul_ptrA, Fv, tpv_conjTranspose]
  have h := G.bridge gi (fun j => (fL (v' j))ᴴ) M
  have e : siteHom α (Cfg d r) (tpv fun j => (fL (v' j))ᴴ)
      * ((G.Ug)ᴴ * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (tpv gi)) * G.Ug)
      = siteHom α (Cfg d r) (tpv fun j => (fL (v' j))ᴴ) * (G.Ug)ᴴ
        * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) (tpv gi)) * G.Ug := by
    simp only [Matrix.mul_assoc]
  rw [e, h]
  have hD : ((d : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  field_simp

theorem cf_TcU [NeZero d] [Nonempty α] (v v' : Fin r → Lt d) :
    cf v' (G.TcU (Fv v)) = tauA (G.chn (ext1 fun j => fL (v j))
      (ext1 fun j => (fL (v' j))ᴴ) 0 r 1) := by
  rw [TcU_eq_Tb, Fv, cf_Tb]

/-! ### Norm bounds and the adjoint channel -/

lemma hn_ptrA_le [Nonempty α] (Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    Real.sqrt (Fintype.card α) * hn (ptrA Z) ≤ hn Z := by
  have h := hn_sq_pyth Z
  rw [hn_siteHom] at h
  have h2 : (Real.sqrt (Fintype.card α) * hn (ptrA Z)) ^ 2 ≤ hn Z ^ 2 := by
    nlinarith [sq_nonneg (hn (Z - siteHom α (Cfg d r) (ptrA Z)))]
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hn_nonneg _)) (hn_nonneg _)
    two_ne_zero).1 h2

lemma hn_conj_Ug (X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    hn ((G.Ug)ᴴ * X * G.Ug) = hn X := by
  rw [hn_mul_unitary_right G.Ug_unitary.2, hn_mul_unitary_left G.Ug_unitary.2]

lemma hn_conj_Ug' (X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    hn (G.Ug * X * (G.Ug)ᴴ) = hn X := by
  have h1 : (G.Ug (r := r))ᴴ * (G.Ug)ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact G.Ug_unitary.1
  rw [hn_mul_unitary_right h1]
  conv_lhs => rw [← conjTranspose_conjTranspose (G.Ug (r := r))]
  rw [hn_mul_unitary_left h1]

lemma sqrt_card_pos [Nonempty α] : 0 < Real.sqrt (Fintype.card α) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- `𝒯_I` is a contraction for the normalized Hilbert–Schmidt norm. -/
theorem nrmA_TcU_le [NeZero d] [Nonempty α] (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    nrmA (G.TcU Y) ≤ nrmA Y := by
  rw [nrmA_eq, nrmA_eq]
  have h := hn_ptrA_le ((G.Ug)ᴴ * siteHom α (Cfg d r) Y * G.Ug)
  rw [G.hn_conj_Ug, hn_siteHom] at h
  have h2 : hn (G.TcU Y) ≤ hn Y := le_of_mul_le_mul_left h (sqrt_card_pos (α := α))
  gcongr

theorem nrmA_TcA_le [NeZero d] [Nonempty α] (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    nrmA (G.TcA Y) ≤ nrmA Y := by
  rw [nrmA_eq, nrmA_eq]
  have h := hn_ptrA_le (G.Ug * siteHom α (Cfg d r) Y * (G.Ug)ᴴ)
  rw [G.hn_conj_Ug', hn_siteHom] at h
  have h2 : hn (G.TcA Y) ≤ hn Y := le_of_mul_le_mul_left h (sqrt_card_pos (α := α))
  gcongr

/-- The boundary row `τ_A(U^*(M ⊗ 1)U)` has norm at most `‖M‖_A = hn M/√dim Aux`. -/
theorem nrmA_Tb_one_le [NeZero d] [Nonempty α] (M : Matrix α α ℂ) :
    nrmA (G.Tb M (1 : Matrix (Cfg d r) (Cfg d r) ℂ)) ≤ hn M / Real.sqrt (Fintype.card α) := by
  rw [nrmA_eq]
  have h := hn_ptrA_le ((G.Ug)ᴴ * (auxHom α (Cfg d r) M * siteHom α (Cfg d r) 1) * G.Ug)
  rw [G.hn_conj_Ug, map_one, Matrix.mul_one, hn_auxHom, card_Cfg] at h
  have hA := sqrt_card_pos (α := α)
  have hD : 0 < Real.sqrt ((d : ℝ) ^ r) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)); positivity)
  rw [div_le_div_iff₀ hD hA]
  unfold Tb
  rw [map_one, Matrix.mul_one] at *
  linarith [h]

/-- `⟨Y', 𝒯 Y⟩ = ⟨𝒯^* Y', Y⟩` for the trace pairing. -/
theorem trace_TcU_adj [Nonempty α] (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) :
    trace (Y'ᴴ * G.TcU Y) = trace ((G.TcA Y')ᴴ * Y) := by
  unfold TcU TcA
  rw [trace_mul_ptrA, ptrA_conjTranspose, Matrix.trace_mul_comm (ptrA _) Y, trace_mul_ptrA]
  apply congrArg (fun z : ℂ => (Fintype.card α : ℂ)⁻¹ * z)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom,
    trace_cyc4]
  simp only [Matrix.mul_assoc]

lemma cf_TcU_TcA [NeZero d] [Nonempty α] (v v' : Fin r → Lt d) :
    cf v' (G.TcU (Fv v)) = conj (cf v (G.TcA (Fv v'))) := by
  unfold cf
  rw [trace_TcU_adj, map_mul]
  congr 1
  · simp
  · rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]

lemma TcA_add (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcA (Y + Y') = G.TcA Y + G.TcA Y' := by
  unfold TcA; rw [map_add, Matrix.mul_add, Matrix.add_mul, ptrA_add]

lemma TcA_smul (x : ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcA (x • Y) = x • G.TcA Y := by
  unfold TcA; rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ptrA_smul]

lemma TcU_add (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcU (Y + Y') = G.TcU Y + G.TcU Y' := by
  unfold TcU; rw [map_add, Matrix.mul_add, Matrix.add_mul, ptrA_add]

lemma TcU_smul (x : ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcU (x • Y) = x • G.TcU Y := by
  unfold TcU; rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ptrA_smul]

/-- `𝒯_I` as a linear map. -/
def TcUL : Matrix (Cfg d r) (Cfg d r) ℂ →ₗ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ where
  toFun := G.TcU
  map_add' := G.TcU_add
  map_smul' := fun c Y => G.TcU_smul c Y

/-- `𝒯_I^*` as a linear map. -/
def TcAL : Matrix (Cfg d r) (Cfg d r) ℂ →ₗ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ where
  toFun := G.TcA
  map_add' := G.TcA_add
  map_smul' := fun c Y => G.TcA_smul c Y

lemma TcU_sum {ι : Type*} (t : Finset ι) (f : ι → Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcU (∑ i ∈ t, f i) = ∑ i ∈ t, G.TcU (f i) := map_sum G.TcUL f t

lemma TcA_sum {ι : Type*} (t : Finset ι) (f : ι → Matrix (Cfg d r) (Cfg d r) ℂ) :
    G.TcA (∑ i ∈ t, f i) = ∑ i ∈ t, G.TcA (f i) := map_sum G.TcAL f t

lemma ptrA_siteHomG [Nonempty α] {β : Type*} [Fintype β] [DecidableEq β] (Y : Matrix β β ℂ) :
    ptrA (siteHom α β Y) = Y := by
  ext c c'
  simp only [ptrA, siteHom_apply, kronecker_apply, Matrix.one_apply, if_true, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma ptrA_one' [Nonempty α] : ptrA (1 : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) = 1 := by
  rw [← map_one (siteHom α (Cfg d r)), ptrA_siteHomG]

/-- `𝒯_I(1) = 1`. -/
lemma TcU_one [Nonempty α] : G.TcU (1 : Matrix (Cfg d r) (Cfg d r) ℂ) = 1 := by
  unfold TcU; rw [map_one, Matrix.mul_one, G.Ug_unitary.1, ptrA_one']

/-- `𝒯_I^*(1) = 1`. -/
lemma TcA_one [Nonempty α] : G.TcA (1 : Matrix (Cfg d r) (Cfg d r) ℂ) = 1 := by
  unfold TcA; rw [map_one, Matrix.mul_one, G.Ug_unitary.2, ptrA_one']

end Gate

end Kpz.Rows
