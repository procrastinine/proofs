import Kpz.LaxFamily.SectorChain

/-!
# Creation and erasure for every two-eigenvalue Lax family (lem:create)

The proof of thm:lax-family replaces lem:create by its Lax-family form: by (R1),
`[Y ⊗ 1, R] = -(iκ_X/√W_s) Σ_b [T^b, Y] ⊗ D^b`, of squared norm `(κ_X² c_V/W_s)⟨Y, 𝒞Y⟩`, so
creation costs at most `κ_X √(c_V C_deg)(D+1)/√W_s` on `𝒟_D` (and `κ(D)` becomes
`κ_X √(c_V C_deg)(D+3)/√W_s`); the degree rises by at most two per site because `Z_s` is affine
in the `T^b` and by (R5); and `‖(𝒱₀ - 1)|_{𝒟_D}‖ ≤ (κ_X² c_V/(2W_s)) C_deg (D+1)²` by
lem:lf-onesite(i).

* `liftSub P`: the operators on `ℂ^α ⊗ ℂ^κ` whose blocks lie in `P`;
* `blkM_ptr_SU`: the blocks of the partial trace over site `j`;
* `hn_cas_le`: on a subspace preserved by `𝒞` on which `𝒞 ≤ λ` as a form, `‖𝒞M‖ ≤ λ‖M‖`;
* `ptr_conj_lax`: lem:lf-onesite(i) with spectators,
  `τ_j(R_j^* Y R_j) = Y - (κ_X² c_V/(2W_s)) (𝒞 ⊗ id) Y` for `Y` acting trivially on site `j`;
* `laxFrame`: the frame of the block estimate (`Kpz.CurrentBound.Frame`) for the gate
  `R_s(0)` of a Lax family, with the filtration of (R5).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.CurrentBound Kpz.Lax Kpz.Rows
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### Operators whose blocks lie in a subspace -/

section LiftSub

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

lemma blkM_zero (c c' : κ) : blkM (0 : Matrix (α × κ) (α × κ) ℂ) c c' = 0 := by ext; rfl

lemma blkM_sum {β : Type*} (t : Finset β) (Z : β → Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (∑ i ∈ t, Z i) c c' = ∑ i ∈ t, blkM (Z i) c c' := by
  ext a a'; simp only [blkM, Matrix.of_apply, Matrix.sum_apply]

/-- The operators on `ℂ^α ⊗ ℂ^κ` all of whose blocks lie in `P`. -/
def liftSub (P : Submodule ℂ (Matrix α α ℂ)) : Submodule ℂ (Matrix (α × κ) (α × κ) ℂ) where
  carrier := {Y | ∀ c c', blkM Y c c' ∈ P}
  add_mem' hY hY' c c' := by rw [blkM_add]; exact P.add_mem (hY c c') (hY' c c')
  zero_mem' c c' := by rw [blkM_zero]; exact P.zero_mem
  smul_mem' z Y hY c c' := by rw [blkM_smul]; exact P.smul_mem z (hY c c')

lemma mem_liftSub {P : Submodule ℂ (Matrix α α ℂ)} {Y : Matrix (α × κ) (α × κ) ℂ} :
    Y ∈ liftSub P ↔ ∀ c c', blkM Y c c' ∈ P := Iff.rfl

lemma liftSub_mono {P P' : Submodule ℂ (Matrix α α ℂ)} (h : P ≤ P') :
    liftSub (κ := κ) P ≤ liftSub P' := fun _ hY c c' => h (hY c c')

lemma onekron_mul_mem {P : Submodule ℂ (Matrix α α ℂ)} (B : Matrix κ κ ℂ)
    {Y : Matrix (α × κ) (α × κ) ℂ} (hY : Y ∈ liftSub P) :
    ((1 : Matrix α α ℂ) ⊗ₖ B) * Y ∈ liftSub P := fun c c' => by
  rw [blkM_onekron_mul]; exact P.sum_mem fun y _ => P.smul_mem _ (hY y c')

lemma mul_onekron_mem {P : Submodule ℂ (Matrix α α ℂ)} (B : Matrix κ κ ℂ)
    {Y : Matrix (α × κ) (α × κ) ℂ} (hY : Y ∈ liftSub P) :
    Y * ((1 : Matrix α α ℂ) ⊗ₖ B) ∈ liftSub P := fun c c' => by
  rw [blkM_mul_onekron]; exact P.sum_mem fun y _ => P.smul_mem _ (hY c y)

lemma kron_one_mul_mem {P P' : Submodule ℂ (Matrix α α ℂ)} (M : Matrix α α ℂ)
    (hM : ∀ X ∈ P, M * X ∈ P') {Y : Matrix (α × κ) (α × κ) ℂ} (hY : Y ∈ liftSub P) :
    (M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y ∈ liftSub P' := fun c c' => by
  rw [blkM_kron_mul]; exact hM _ (hY c c')

lemma mul_kron_one_mem {P P' : Submodule ℂ (Matrix α α ℂ)} (M : Matrix α α ℂ)
    (hM : ∀ X ∈ P, X * M ∈ P') {Y : Matrix (α × κ) (α × κ) ℂ} (hY : Y ∈ liftSub P) :
    Y * (M ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ liftSub P' := fun c c' => by
  rw [blkM_mul_kron]; exact hM _ (hY c c')

lemma liftL_mem {P : Submodule ℂ (Matrix α α ℂ)} (φ : Module.End ℂ (Matrix α α ℂ))
    (hφ : ∀ X ∈ P, φ X ∈ P) {Y : Matrix (α × κ) (α × κ) ℂ} (hY : Y ∈ liftSub P) :
    liftL φ Y ∈ liftSub P := fun c c' => by
  rw [blkM_liftL]; exact hφ _ (hY c c')

lemma hn_sq_liftL (φ : Module.End ℂ (Matrix α α ℂ)) (Y : Matrix (α × κ) (α × κ) ℂ) :
    hn (liftL φ Y) ^ 2 = ∑ c, ∑ c', hn (φ (blkM Y c c')) ^ 2 := by
  rw [hn_sq_blkM]; simp_rw [blkM_liftL]

/-- A blockwise bound lifts: if `‖φ X‖ ≤ λ‖X‖` on `P`, then `‖(φ ⊗ id) Y‖ ≤ λ‖Y‖` on
`liftSub P`. -/
lemma hn_liftL_le {P : Submodule ℂ (Matrix α α ℂ)} (φ : Module.End ℂ (Matrix α α ℂ)) {lam : ℝ}
    (hlam : 0 ≤ lam) (hφ : ∀ X ∈ P, hn (φ X) ≤ lam * hn X) {Y : Matrix (α × κ) (α × κ) ℂ}
    (hY : Y ∈ liftSub P) : hn (liftL φ Y) ≤ lam * hn Y := by
  have h : hn (liftL φ Y) ^ 2 ≤ (lam * hn Y) ^ 2 := by
    rw [hn_sq_liftL, mul_pow, hn_sq_blkM, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hn_nonneg _) (hφ _ (hY c c')) 2
  exact (pow_le_pow_iff_left₀ (hn_nonneg _) (mul_nonneg hlam (hn_nonneg _)) two_ne_zero).1 h

end LiftSub

/-! ### The blocks of the partial trace over a site -/

section SiteBlocks

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

/-- The blocks of `τ_j W`: `(τ_j W)_{cc'} = δ_{c_j c'_j} d⁻¹ Σ_x W_{c[j↦x], c'[j↦x]}`. -/
lemma blkM_ptr_SU (j : Fin r) (W : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (c c' : Cfg d r) :
    blkM ((SU α j).ptr W) c c' = if c j = c' j then
      ((d : ℂ))⁻¹ • ∑ x, blkM W (Function.update c j x) (Function.update c' j x) else 0 := by
  ext a a'
  have h : ∀ x y : Fin d, ((SU α j).E x y * W * (SU α j).E y x) (a, c) (a', c')
      = if x = c j ∧ x = c' j then W (a, Function.update c j y) (a', Function.update c' j y)
        else 0 := by
    intro x y
    rw [SU_E, SU_E, siteHom_apply, siteHom_apply, mul_onekron_apply]
    simp_rw [onekron_mul_apply]
    have e1 : ∀ z : Cfg d r, ∑ y', loc j (eu x y) c y' * W (a, y') (a', z)
        = (loc j (eu x y) * Matrix.of fun e e' => W (a, e) (a', e')) c z := by
      intro z; rw [Matrix.mul_apply]; rfl
    simp_rw [e1, ← Matrix.mul_apply]
    rw [mul_loc_apply]
    simp_rw [loc_mul_apply, eu_apply, Matrix.of_apply]
    simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases hx : x = c j <;> by_cases hx' : x = c' j <;> simp [hx, hx']
  simp only [blkM, Matrix.of_apply]
  unfold MU.ptr
  rw [Matrix.smul_apply, Fintype.card_fin]
  simp only [Matrix.sum_apply, h, smul_eq_mul]
  split_ifs with hc
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1
    rw [Finset.sum_eq_single (c j)]
    · simp [hc]
    · intro b _ hb
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hb]
    · simp
  · rw [Matrix.zero_apply]
    have : ∀ x y : Fin d, (if x = c j ∧ x = c' j then
        W (a, Function.update c j y) (a', Function.update c' j y) else 0) = 0 := by
      intro x y; rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd (h1 ▸ h2) hc
    simp [this]

end SiteBlocks

section Casimir

variable {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α]

lemma trace_mul_comm_sub (T X Y : Matrix α α ℂ) :
    trace (X * (T * Y - Y * T)) = -trace ((T * X - X * T) * Y) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (X * Y) T, ← Matrix.mul_assoc]
  ring

namespace Rep

variable (A : Rep S.𝔤 α)

lemma cas_conjTranspose (M : Matrix α α ℂ) : A.cas Mᴴ = (A.cas M)ᴴ := by
  unfold Rep.cas
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [conjTranspose_sub, conjTranspose_mul, A.herm b]
  noncomm_ring

/-- `𝒞` is self-adjoint for the Hilbert–Schmidt inner product. -/
lemma trace_cas_symm (X Y : Matrix α α ℂ) : trace (Xᴴ * A.cas Y) = trace ((A.cas X)ᴴ * Y) := by
  rw [← A.cas_conjTranspose]
  unfold Rep.cas
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [trace_mul_comm_sub, trace_mul_comm_sub (A.T b) (A.T b * Xᴴ - Xᴴ * A.T b) Y, neg_neg]

/-- `Re tr(M^* 𝒞 M) = Σ_b ‖[T^b, M]‖²`. -/
lemma re_trace_cas (M : Matrix α α ℂ) :
    (trace (Mᴴ * A.cas M)).re = ∑ b, hn (A.T b * M - M * A.T b) ^ 2 := by
  unfold Rep.cas
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [trace_mul_comm_sub, hn_sq]
  have e : (A.T b * M - M * A.T b)ᴴ = -(A.T b * Mᴴ - Mᴴ * A.T b) := by
    simp only [conjTranspose_sub, conjTranspose_mul, A.herm b, neg_sub]
  rw [e, Matrix.neg_mul, trace_neg]

end Rep

namespace Rep

variable (A : Rep S.𝔤 α)

/-- On a subspace preserved by `𝒞` on which `𝒞 ≤ λ` as a quadratic form, `‖𝒞M‖ ≤ λ‖M‖`
(`𝒞` is positive and self-adjoint). -/
lemma hn_cas_le {P : Submodule ℂ (Matrix α α ℂ)} (hP : ∀ M ∈ P, A.cas M ∈ P) {lam : ℝ}
    (hlam : 0 ≤ lam) (hb : ∀ M ∈ P, (trace (Mᴴ * A.cas M)).re ≤ lam * hn M ^ 2)
    {M : Matrix α α ℂ} (hM : M ∈ P) : hn (A.cas M) ≤ lam * hn M := by
  have hq : ∀ X, 0 ≤ (trace (Xᴴ * A.cas X)).re := fun X => by
    rw [A.re_trace_cas]; positivity
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0
    have h1 := hb M hM
    rw [A.re_trace_cas, zero_mul] at h1
    have hz : ∀ b, A.T b * M - M * A.T b = 0 := by
      intro b
      refine hn_eq_zero ?_
      have hle := Finset.single_le_sum (fun b _ => sq_nonneg (hn (A.T b * M - M * A.T b)))
        (Finset.mem_univ b)
      have : hn (A.T b * M - M * A.T b) ^ 2 = 0 := le_antisymm (hle.trans h1) (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have : A.cas M = 0 := by
      unfold Rep.cas
      exact Finset.sum_eq_zero fun b _ => by rw [hz b]; simp
    rw [this, zero_mul]
    exact le_of_eq (by unfold hn; simp)
  · set C := A.cas M with hCdef
    have hsa : trace (Mᴴ * A.cas C) = trace (Cᴴ * C) := by rw [A.trace_cas_symm]
    have hcas : A.cas (C - (lam : ℂ) • M) = A.cas C - (lam : ℂ) • C := by
      rw [← A.casL_apply, map_sub, map_smul]; rfl
    have hexp : (trace ((C - (lam : ℂ) • M)ᴴ * A.cas (C - (lam : ℂ) • M))).re
        = (trace (Cᴴ * A.cas C)).re - 2 * lam * hn C ^ 2
          + lam ^ 2 * (trace (Mᴴ * A.cas M)).re := by
      rw [hcas, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub,
        trace_smul, hsa, smul_eq_mul, ← hCdef]
      rw [hn_sq C]
      simp only [Complex.sub_re, Complex.re_ofReal_mul]
      ring
    have h1 := hq (C - (lam : ℂ) • M)
    have h2 := hb C (hP M hM)
    have h3 := hb M hM
    rw [hexp] at h1
    have h3' : lam ^ 2 * (trace (Mᴴ * A.cas M)).re ≤ lam ^ 2 * (lam * hn M ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h4 : lam * hn C ^ 2 ≤ lam * (lam ^ 2 * hn M ^ 2) := by linarith
    have h5 : hn C ^ 2 ≤ (lam * hn M) ^ 2 := by
      rw [mul_pow]; exact le_of_mul_le_mul_left h4 hpos
    exact (pow_le_pow_iff_left₀ (hn_nonneg _) (mul_nonneg hpos.le (hn_nonneg _))
      two_ne_zero).1 h5

end Rep

end Casimir

namespace LaxData.Filtration

variable {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α] {A : Rep S.𝔤 α}
  {Cdeg : ℝ} (Fl : LaxData.Filtration A Cdeg)

lemma cas_mem {m : ℕ} {M : Matrix α α ℂ} (hM : M ∈ Fl.D m) : A.cas M ∈ Fl.D m := by
  unfold Rep.cas
  refine Submodule.sum_mem _ fun b _ => ?_
  have h2 := Fl.inv m b _ (Fl.inv m b M hM)
  simpa [adM] using h2

include Fl in
lemma Cdeg_nonneg [Nonempty α] : 0 ≤ Cdeg := by
  have h1 : (1 : Matrix α α ℂ) ∈ Fl.D 0 := by rw [Fl.zero]; exact Submodule.mem_span_singleton_self 1
  have h := Fl.cas 0 1 h1
  have hc : A.cas 1 = 0 := by unfold Rep.cas; simp
  rw [hc, Matrix.mul_zero, trace_zero, Complex.zero_re, conjTranspose_one, Matrix.mul_one,
    trace_one] at h
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  norm_num at h
  exact nonneg_of_mul_nonneg_left h hpos

/-- `‖𝒞M‖ ≤ C_deg (m+1)² ‖M‖` on `𝒟_m`. -/
lemma hn_cas_le [Nonempty α] {m : ℕ} {M : Matrix α α ℂ} (hM : M ∈ Fl.D m) :
    hn (A.cas M) ≤ Cdeg * ((m : ℝ) + 1) ^ 2 * hn M :=
  A.hn_cas_le (P := Fl.D m) (fun _ hX => Fl.cas_mem hX)
    (mul_nonneg Fl.Cdeg_nonneg (by positivity))
    (fun X hX => by rw [hn_sq]; exact Fl.cas m X hX) hM

end LaxData.Filtration

section SiteFacts

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

lemma SU_star (j : Fin r) : (SU (d := d) α j).Star := fun a b => by
  rw [SU_E, SU_E, conjTranspose_siteHom, conjTranspose_loc]
  unfold eu; rw [conjTranspose_single_one]

lemma SU_commutes {i j : Fin r} (hij : i ≠ j) : (SU (d := d) α i).Commutes (SU α j) :=
  fun a b c e => by rw [SU_E, SU_E, ← map_mul, ← map_mul, loc_comm hij]

lemma SU_comm_auxHom (j : Fin r) (M : Matrix α α ℂ) :
    (SU (d := d) α j).Comm (auxHom α (Cfg d r) M) := fun a b => by
  rw [SU_E]; exact aux_site_comm _ _

lemma siteHom_loc_eq_sum (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    siteHom α (Cfg d r) (loc j o) = ∑ a, ∑ b, o a b • (SU α j).E a b := by
  rw [loc_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, SU_E, siteMU_E]

lemma SU_comm_siteHom {j : Fin r} {Y : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hY : (SU α j).Comm Y) (o : Matrix (Fin d) (Fin d) ℂ) :
    Y * siteHom α (Cfg d r) (loc j o) = siteHom α (Cfg d r) (loc j o) * Y := by
  rw [siteHom_loc_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hY a b]

lemma thA_kron (j : Fin r) (M : Matrix α α ℂ) (D : Matrix (Fin d) (Fin d) ℂ) :
    thA j (M ⊗ₖ D) = auxHom α (Cfg d r) M * siteHom α (Cfg d r) (loc j D) := by
  have e : M ⊗ₖ D = auxHom α (Fin d) M * siteHom α (Fin d) D := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, map_mul, thA_aux, thA_site]

/-- `Tr(X (1 ⊗ o_j)) = Tr(X) τ(o)` for `X` acting trivially on site `j`. -/
lemma trace_mul_siteHom_loc [NeZero d] {j : Fin r} {X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hX : (SU α j).Comm X) (o : Matrix (Fin d) (Fin d) ℂ) :
    trace (X * siteHom α (Cfg d r) (loc j o)) = trace X * ntr o := by
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  rw [← (SU α j).trace_ptr, (SU α j).ptr_mul_left hX, ← thA_site, Gate.ptr_thA, ptrS_siteHom,
    map_smul, map_one, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, mul_comm]
  unfold ntr; rw [Fintype.card_fin]

end SiteFacts


/-! ### The gate `R_s(0)` of a Lax family at a site -/

section LaxGate

variable {N n : ℕ} {S : Setting N n} {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
  (A : Rep S.𝔤 α)

lemma MU.comm_conjTranspose {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    {U : MU (Matrix m m ℂ) ι} (hU : U.Star) {x : Matrix m m ℂ} (hx : U.Comm x) : U.Comm xᴴ := by
  intro a b
  have := congrArg conjTranspose (hx b a)
  rw [conjTranspose_mul, conjTranspose_mul, hU] at this
  exact this.symm

/-- `Z` at site `j`: `κ_X Σ_b (T^b ⊗ 1)(1 ⊗ D^b_j) + c`. -/
lemma thA_Zof (j : Fin r) (κX c : ℝ) :
    thA j (Zof A κX c) = (κX : ℂ) • ∑ b, auxHom α (Cfg n r) (A.T b)
      * siteHom α (Cfg n r) (loc j (S.V.T b)) + (c : ℂ) • 1 := by
  unfold Zof
  rw [map_add, map_smul, map_smul, map_one, map_sum]
  simp_rw [thA_kron]

lemma Rg_lax (G : Gate α n) {κX c Ws : ℝ} (hG : G.R = Rof A κX c Ws 0) (j : Fin r) :
    G.Rg j = ((Real.sqrt Ws)⁻¹ : ℂ) • (Complex.I • thA j (Zof A κX c)) := by
  unfold Gate.Rg; rw [hG]; unfold Rof
  rw [map_smul, map_add, map_smul, map_smul, map_one]
  simp

lemma Rg_star_lax (G : Gate α n) {κX c Ws : ℝ} (hG : G.R = Rof A κX c Ws 0) (j : Fin r) :
    (G.Rg j)ᴴ = -G.Rg j := by
  have h : G.Rᴴ = -G.R := by
    rw [hG, Rof_conjTranspose]; unfold Rof; simp
  unfold Gate.Rg; rw [← thA_conjTranspose, h, map_neg]

lemma Rg_comm_of_ne (G : Gate α n) {j k : Fin r} (hjk : j ≠ k) : (SU α j).Comm (G.Rg k) :=
  fun a b => by
    rw [SU_E]
    exact ((G.commute_siteHom_Rg (j := k) (fun a' b' => loc_comm hjk _ _)).1).eq.symm

/-- `[Y, Z_j] = κ_X Σ_b [Y, T^b ⊗ 1](1 ⊗ D^b_j)` for `Y` acting trivially on site `j`. -/
lemma comm_thA_Zof {j : Fin r} {Y : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hY : (SU α j).Comm Y)
    (κX c : ℝ) :
    Y * thA j (Zof A κX c) - thA j (Zof A κX c) * Y
      = (κX : ℂ) • ∑ b, (Y * auxHom α (Cfg n r) (A.T b) - auxHom α (Cfg n r) (A.T b) * Y)
        * siteHom α (Cfg n r) (loc j (S.V.T b)) := by
  have hterm : ∀ b, Y * (auxHom α (Cfg n r) (A.T b) * siteHom α (Cfg n r) (loc j (S.V.T b)))
      - auxHom α (Cfg n r) (A.T b) * siteHom α (Cfg n r) (loc j (S.V.T b)) * Y
      = (Y * auxHom α (Cfg n r) (A.T b) - auxHom α (Cfg n r) (A.T b) * Y)
        * siteHom α (Cfg n r) (loc j (S.V.T b)) := by
    intro b
    rw [Matrix.mul_assoc (auxHom α (Cfg n r) (A.T b)), ← SU_comm_siteHom hY, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [thA_Zof]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [show ∀ (P Q : Matrix (α × Cfg n r) (α × Cfg n r) ℂ),
      (κX : ℂ) • P + (c : ℂ) • Y - ((κX : ℂ) • Q + (c : ℂ) • Y) = (κX : ℂ) • (P - Q) from
    fun P Q => by rw [smul_sub]; abel, ← Finset.sum_sub_distrib]
  simp_rw [hterm]

/-- `‖Σ_b X_b (1 ⊗ D^b_j)‖² = c_V Σ_b ‖X_b‖²` for `X_b` acting trivially on site `j`. -/
lemma hn_sq_sum_mul_siteHom [NeZero n] {j : Fin r} (X : Fin N → Matrix (α × Cfg n r) (α × Cfg n r) ℂ)
    (hX : ∀ b, (SU α j).Comm (X b)) :
    hn (∑ b, X b * siteHom α (Cfg n r) (loc j (S.V.T b))) ^ 2 = S.V.cT * ∑ b, hn (X b) ^ 2 := by
  have hterm : ∀ b c, trace ((X b * siteHom α (Cfg n r) (loc j (S.V.T b)))ᴴ
      * (X c * siteHom α (Cfg n r) (loc j (S.V.T c))))
      = trace ((X b)ᴴ * X c) * (if c = b then (S.V.cT : ℂ) else 0) := by
    intro b c
    rw [conjTranspose_mul, conjTranspose_siteHom, conjTranspose_loc, S.V.herm,
      show siteHom α (Cfg n r) (loc j (S.V.T b)) * (X b)ᴴ * (X c * siteHom α (Cfg n r) (loc j (S.V.T c)))
        = siteHom α (Cfg n r) (loc j (S.V.T b)) * ((X b)ᴴ * X c * siteHom α (Cfg n r) (loc j (S.V.T c)))
        by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, ← map_mul, loc_mul_loc,
      trace_mul_siteHom_loc ((SU α j).comm_mul (MU.comm_conjTranspose (SU_star j) (hX b)) (hX c)),
      S.V.trace_orth c b]
  rw [hn_sq, conjTranspose_sum, Finset.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, trace_sum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single b (fun c _ hc => by rw [if_neg hc, mul_zero]) (by simp), if_pos rfl,
    hn_sq, Complex.re_mul_ofReal, mul_comm]

variable {A}

/-- `Σ_b ‖[T^b ⊗ 1, Y]‖² = ⟨Y, (𝒞 ⊗ id) Y⟩ ≤ C_deg (D+1)² ‖Y‖²` on `𝒟_D ⊗ End(ℂ^κ)`. -/
lemma sum_hn_comm_aux_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Cdeg : ℝ}
    (Fl : LaxData.Filtration A Cdeg) {D : ℕ} {Y : Matrix (α × κ) (α × κ) ℂ}
    (hY : Y ∈ liftSub (Fl.D D)) :
    ∑ b, hn (auxHom α κ (A.T b) * Y - Y * auxHom α κ (A.T b)) ^ 2
      ≤ Cdeg * ((D : ℝ) + 1) ^ 2 * hn Y ^ 2 := by
  have hblk : ∀ b c c', blkM (auxHom α κ (A.T b) * Y - Y * auxHom α κ (A.T b)) c c'
      = A.T b * blkM Y c c' - blkM Y c c' * A.T b := by
    intro b c c'; rw [blkM_sub, auxHom_apply, blkM_kron_mul, blkM_mul_kron]
  simp_rw [hn_sq_blkM, hblk]
  calc ∑ b, ∑ c, ∑ c', hn (A.T b * blkM Y c c' - blkM Y c c' * A.T b) ^ 2
      = ∑ c, ∑ c', ∑ b, hn (A.T b * blkM Y c c' - blkM Y c c' * A.T b) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ c', (trace ((blkM Y c c')ᴴ * A.cas (blkM Y c c'))).re := by
        simp_rw [A.re_trace_cas]
    _ ≤ ∑ c, ∑ c', Cdeg * ((D : ℝ) + 1) ^ 2 * hn (blkM Y c c') ^ 2 :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => by
          rw [hn_sq]; exact Fl.cas D _ (hY c c')
    _ = _ := by simp_rw [Finset.mul_sum]

end LaxGate

/-! ### lem:create for the gate `R_s(0)` -/

section LaxCreate

variable {N n : ℕ} {S : Setting N n} {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
  {A : Rep S.𝔤 α} [NeZero n]

/-- **lem:lf-onesite(i) with spectators**: for `Y` acting trivially on site `j`,
`τ_j(R_j^* Y R_j) = Y - (κ_X² c_V/(2W_s)) (𝒞 ⊗ id) Y`. -/
theorem ptr_conj_lax (G : Gate α n) {κX c Ws : ℝ} (hG : G.R = Rof A κX c Ws 0) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) {j : Fin r}
    {Y : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hY : (SU α j).Comm Y) :
    (SU α j).ptr ((G.Rg j)ᴴ * Y * G.Rg j)
      = Y - ((κX ^ 2 * S.V.cT / (2 * Ws) : ℝ) : ℂ) • liftL A.casL Y := by
  set x0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine blkM_ext fun σ σ' => ?_
  set M := blkM Y (Function.update σ j x0) (Function.update σ' j x0) with hM
  have hY' : blkM Y σ σ' = if σ j = σ' j then M else 0 := by
    ext a a'
    simp only [M, blkM, Matrix.of_apply]
    rw [SU_comm_apply hY x0]
    split_ifs <;> rfl
  have hb : ∀ x, blkM ((G.Rg j)ᴴ * Y * G.Rg j) (Function.update σ j x) (Function.update σ' j x)
      = blkM (vcj G.R M) x x := by
    intro x
    rw [blkM_conj_Rg G hY x0]
    simp only [Function.update_idem, Function.update_self, M]
  have htr : ((n : ℂ))⁻¹ • ∑ x, blkM (vcj G.R M) x x = trR (vcj G.R M) := by
    ext a a'
    simp only [Matrix.smul_apply, Matrix.sum_apply, blkM, Matrix.of_apply, smul_eq_mul, trR_apply,
      Fintype.card_fin]
  rw [blkM_ptr_SU, blkM_sub, blkM_smul, blkM_liftL, hY']
  split_ifs with h
  · simp_rw [hb]
    rw [htr, vcj_apply, hG, (lfOnesite N n S α A κX c Ws hW hZ).1 M, A.casL_apply]
  · rw [map_zero, smul_zero, sub_zero]

/-- **lem:create(a) for a Lax family**: for `Y ∈ 𝒟_D` acting trivially on site `j`, the
traceless-site part of `R_j^* Y R_j` has norm at most `κ_X √(c_V C_deg)(D+1)/√W_s ‖Y‖`. -/
theorem lax_create [Nonempty α] (G : Gate α n) {κX c Ws Cdeg : ℝ} (hG : G.R = Rof A κX c Ws 0)
    (hκ : 0 ≤ κX) (hW : 0 < Ws) (Fl : LaxData.Filtration A Cdeg) (j : Fin r) (D : ℕ)
    {Y : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hY : Y ∈ liftSub (Fl.D D))
    (hYU : (SU α j).Comm Y) :
    hn ((G.Rg j)ᴴ * Y * G.Rg j - (SU α j).ptr ((G.Rg j)ᴴ * Y * G.Rg j))
      ≤ κX * Real.sqrt (S.V.cT * Cdeg) * ((D : ℝ) + 1) / Real.sqrt Ws * hn Y := by
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hC := Fl.Cdeg_nonneg
  have hV := S.cV_pos
  set W := (G.Rg j)ᴴ * Y * G.Rg j
  have e : W - (SU α j).ptr W = (W - Y) - (SU α j).ptr (W - Y) := by
    rw [(SU α j).ptr_sub, (SU α j).ptr_of_comm hYU]; abel
  rw [e]
  refine (hn_sub_ptr_le _ (SU_star j) _).trans ?_
  have hWY : W - Y = (G.Rg j)ᴴ * (Y * G.Rg j - G.Rg j * Y) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (G.Rg_unitary j).1,
      Matrix.one_mul]
  rw [hWY, hn_mul_unitary_left (G.Rg_unitary j).2, Rg_lax A G hG j]
  rw [show ∀ (k : ℂ) (Q : Matrix (α × Cfg n r) (α × Cfg n r) ℂ),
      Y * (k • (Complex.I • Q)) - k • (Complex.I • Q) * Y = k • (Complex.I • (Y * Q - Q * Y)) from
    fun k Q => by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub],
    comm_thA_Zof A hYU]
  set X : Fin N → Matrix (α × Cfg n r) (α × Cfg n r) ℂ :=
    fun b => Y * auxHom α (Cfg n r) (A.T b) - auxHom α (Cfg n r) (A.T b) * Y
  have hX : ∀ b, (SU α j).Comm (X b) := fun b =>
    (SU α j).comm_sub ((SU α j).comm_mul hYU (SU_comm_auxHom j _))
      ((SU α j).comm_mul (SU_comm_auxHom j _) hYU)
  have hsum : ∑ b, hn (X b) ^ 2 ≤ Cdeg * ((D : ℝ) + 1) ^ 2 * hn Y ^ 2 := by
    refine le_of_eq_of_le ?_ (sum_hn_comm_aux_le Fl hY)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hn_neg]; simp only [X, neg_sub]
  have hk : ‖((Real.sqrt Ws)⁻¹ : ℂ)‖ = (Real.sqrt Ws)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply hn_le_of_sq_le (by positivity)
  rw [hn_smul, hn_smul, hn_smul, hk, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hκ, mul_pow, mul_pow, mul_pow, hn_sq_sum_mul_siteHom X hX, div_pow,
    mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hV.le hC), inv_pow, Real.sq_sqrt hW.le, one_pow,
    one_mul]
  have hWs : 0 < Ws⁻¹ := inv_pos.2 hW
  calc Ws⁻¹ * (κX ^ 2 * (S.V.cT * ∑ b, hn (X b) ^ 2))
      ≤ Ws⁻¹ * (κX ^ 2 * (S.V.cT * (Cdeg * ((D : ℝ) + 1) ^ 2 * hn Y ^ 2))) := by gcongr
    _ = _ := by field_simp

/-- lem:create(c) for a Lax family: `‖(𝒱₀ - 1)Y‖ ≤ (κ_X² c_V/(2W_s)) C_deg (D+1)² ‖Y‖` on
`𝒟_D`. -/
theorem lax_idb [Nonempty α] (G : Gate α n) {κX c Ws Cdeg : ℝ} (hG : G.R = Rof A κX c Ws 0)
    (hW : 0 < Ws) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (Fl : LaxData.Filtration A Cdeg)
    (j : Fin r) (D : ℕ) {Y : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hY : Y ∈ liftSub (Fl.D D))
    (hYU : (SU α j).Comm Y) :
    hn ((SU α j).ptr ((G.Rg j)ᴴ * Y * G.Rg j) - Y)
      ≤ κX ^ 2 * S.V.cT / (2 * Ws) * (Cdeg * ((D : ℝ) + 1) ^ 2) * hn Y := by
  have hC := Fl.Cdeg_nonneg
  have hV := S.cV_pos
  have h0 : 0 ≤ κX ^ 2 * S.V.cT / (2 * Ws) := by positivity
  rw [ptr_conj_lax G hG hW hZ hYU, sub_sub_cancel_left, hn_neg, hn_smul, Complex.norm_real,
    Real.norm_of_nonneg h0, mul_assoc]
  have := hn_liftL_le (κ := Cfg n r) A.casL (by positivity) (fun X hX => Fl.hn_cas_le hX) hY
  exact mul_le_mul_of_nonneg_left this h0


/-- Multiplication by `Z` at site `j` raises the degree by at most one. -/
lemma Zof_mul_mem {Cdeg : ℝ} (Fl : LaxData.Filtration A Cdeg) (κX c : ℝ) (j : Fin r) {m : ℕ}
    {Y : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hY : Y ∈ liftSub (Fl.D m)) :
    thA j (Zof A κX c) * Y ∈ liftSub (Fl.D (m + 1)) ∧
      Y * thA j (Zof A κX c) ∈ liftSub (Fl.D (m + 1)) := by
  have hY1 : Y ∈ liftSub (Fl.D (m + 1)) := liftSub_mono (Fl.mono (Nat.le_succ m)) hY
  rw [thA_Zof]
  refine ⟨?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Finset.sum_mul, Matrix.smul_mul, Matrix.one_mul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => ?_))
      (Submodule.smul_mem _ _ hY1)
    rw [Matrix.mul_assoc, auxHom_apply, siteHom_apply]
    exact kron_one_mul_mem _ (fun X hX => Fl.mulL m b X hX) (onekron_mul_mem _ hY)
  · rw [Matrix.mul_add, Matrix.mul_smul, Finset.mul_sum, Matrix.mul_smul, Matrix.mul_one]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => ?_))
      (Submodule.smul_mem _ _ hY1)
    rw [← Matrix.mul_assoc, auxHom_apply, siteHom_apply]
    exact mul_onekron_mem _ (mul_kron_one_mem _ (fun X hX => Fl.mulR m b X hX) hY)

end LaxCreate

/-! ### The frame of the block estimate for a Lax family -/

section LaxFrame

variable {N n : ℕ} {S : Setting N n} {α : Type} [Fintype α] [DecidableEq α] {A : Rep S.𝔤 α}
  [NeZero n] [Nonempty α]

/-- **The frame of prop:block for the gate `R(0) = iZ/√W` of a Lax family** (lem:create from
(R1) and the filtration of (R5)): the degree filtration is `𝒟_D ⊗ End((ℂ^n)^{⊗r})`, creation
costs `κ_X √(c_V C_deg)(D+1)/√W` (so `κ(D) = κ_X √(c_V C_deg)(D+3)/√W`), and the
identity-to-identity block costs `(κ_X² c_V/(2W)) C_deg (D+1)²`. -/
def laxFrame (G : Gate α n) {κX c Ws Cdeg : ℝ} (hG : G.R = Rof A κX c Ws 0) (hκ : 0 ≤ κX)
    (hW : 0 < Ws) (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1)
    (Fl : LaxData.Filtration A Cdeg) (r : ℕ) : Frame (α × Cfg n r) n r α where
  U j := SU α j
  V := (stdMU α).map (auxHom α (Cfg n r))
  R j := G.Rg j
  hU j := SU_star j
  hUU _ _ hij := SU_commutes hij
  hV a b := by
    rw [MU.map_E, MU.map_E, conjTranspose_auxHom, stdMU_E, stdMU_E, conjTranspose_single_one]
  hVU j a b c e := by rw [MU.map_E, SU_E]; exact aux_site_comm _ _
  R_unitary k := G.Rg_unitary k
  R_star k := Rg_star_lax A G hG k
  comm_R hjk := Rg_comm_of_ne G hjk
  deg D := liftSub (Fl.D D)
  deg_mono _ _ h := liftSub_mono (Fl.mono h)
  deg_zero z hz c c' := by
    have hcomm : ∀ a b : α, Commute (Matrix.single a b (1 : ℂ)) (blkM z c c') := by
      intro a b
      have h := congrArg (fun Z => blkM Z c c') (hz a b)
      simp only [MU.map_E, stdMU_E, auxHom_apply, blkM_kron_mul, blkM_mul_kron] at h
      exact h.symm
    obtain ⟨x, hx⟩ := Matrix.mem_range_scalar_of_commute_single (fun a b _ => hcomm a b)
    rw [Fl.zero, ← hx, Matrix.scalar_apply, ← smul_one_eq_diagonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  ptr_deg j D Y hY := by
    unfold MU.ptr
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    rw [SU_E, SU_E, siteHom_apply, siteHom_apply]
    exact mul_onekron_mem _ (onekron_mul_mem _ hY)
  Phi_deg j D Y hY := by
    rw [Rg_star_lax A G hG j, Rg_lax A G hG j]
    simp only [neg_mul, Matrix.smul_mul, Matrix.mul_smul]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))))
    exact (Zof_mul_mem Fl κX c j (Zof_mul_mem Fl κX c j hY).1).2
  idb_deg j D Y hY hYU := by
    rw [ptr_conj_lax G hG hW hZ hYU]
    exact Submodule.sub_mem _ hY (Submodule.smul_mem _ _
      (liftL_mem _ (fun X hX => Fl.cas_mem hX) hY))
  ka D := κX * Real.sqrt (S.V.cT * Cdeg) * ((D : ℝ) + 1) / Real.sqrt Ws
  ka_nonneg D := by positivity
  ka_mono D D' h := by
    have : (D : ℝ) ≤ D' := by exact_mod_cast h
    have := Real.sqrt_nonneg (S.V.cT * Cdeg)
    dsimp only
    gcongr
  create j D Y hY hYU := lax_create G hG hκ hW Fl j D hY hYU
  cdeg D := κX ^ 2 * S.V.cT / (2 * Ws) * (Cdeg * ((D : ℝ) + 1) ^ 2)
  cdeg_nonneg D := by
    have := Fl.Cdeg_nonneg; have := S.cV_pos; positivity
  cdeg_mono D D' h := by
    have : (D : ℝ) ≤ D' := by exact_mod_cast h
    have := Fl.Cdeg_nonneg; have := S.cV_pos
    dsimp only
    gcongr
  idb j D Y hY hYU := lax_idb G hG hW hZ Fl j D hY hYU

end LaxFrame

end Kpz.LaxFamily
