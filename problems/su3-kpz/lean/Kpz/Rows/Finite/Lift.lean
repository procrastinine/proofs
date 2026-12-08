import Kpz.Rows.Finite.Sector
import Kpz.Lax.CohAlg

/-!
# The sector chain on `Aux_t ⊗ (ℂ^d)^{⊗r}` (lem:sector-chain(i))

For an operator `Z` on `Big d t r = Aux_t ⊗ (ℂ^d)^{⊗r}`, `blkA c c' Z ∈ End(Aux_t)` is its block
at the site configurations `c, c'`, and `liftA φ` applies a map `φ` of `End(Aux_t)` blockwise
(`φ ⊗ id`). The sector weights are `secW Z l = ‖(Π_l ⊗ id) Z‖^2`.

* `Phi_Fc` — for `Z` trivial on site `j`, `R_j^* Z R_j = Σ_ab (𝒱_ab ⊗ id)(Z) e_ab^{(j)}`
  (lem:onesite(i) and `[X,[X,Z]] = Σ_ab K_ab(Z) e_ab`).
* `secW_Phi` — **lem:sector-chain(i)**: `secW (R_j^* Z R_j) l = Σ_k secW Z k · p_kl`.
* `sum_V_sq` — `𝒱` is isometric: `Σ_ab ‖𝒱_ab Y‖^2 = d ‖Y‖^2`; hence `pkl_row` (`Σ_l p_kl = 1`).
* `liftA_Pj0` — `(Π_0 ⊗ id) Z = 1 ⊗ τ_A(Z)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix Kpz.Lax

namespace Kpz.Rows.Finite

open Kpz.CurrentBound Kpz.Inputs

/-! ### Blocks and blockwise maps -/

section Blocks

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The block `Z_{cc'} ∈ End(α)` of `Z ∈ End(α ⊗ β)`. -/
def blkA (c c' : β) : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun Z := Matrix.of fun a a' => Z (a, c) (a', c')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma blkA_apply (c c' : β) (Z : Matrix (α × β) (α × β) ℂ) (a a' : α) :
    blkA c c' Z a a' = Z (a, c) (a', c') := rfl

/-- `φ ⊗ id`. -/
def liftA (φ : Module.End ℂ (Matrix α α ℂ)) : Module.End ℂ (Matrix (α × β) (α × β) ℂ) where
  toFun Z := Matrix.of fun p q => φ (blkA p.2 q.2 Z) p.1 q.1
  map_add' Z Z' := by ext p q; simp [map_add]
  map_smul' c Z := by ext p q; simp [map_smul]

lemma liftA_apply (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ)
    (p q : α × β) : liftA φ Z p q = φ (blkA p.2 q.2 Z) p.1 q.1 := rfl

lemma blkA_ext {Z Z' : Matrix (α × β) (α × β) ℂ} (h : ∀ c c', blkA c c' Z = blkA c c' Z') :
    Z = Z' := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  exact congrFun (congrFun (h c c') a) a'

lemma blkA_liftA (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ) (c c' : β) :
    blkA c c' (liftA φ Z) = φ (blkA c c' Z) := by
  ext a a'; rfl

lemma liftA_comp (φ ψ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ) :
    liftA φ (liftA ψ Z) = liftA (φ ∘ₗ ψ) Z :=
  blkA_ext fun c c' => by rw [blkA_liftA, blkA_liftA, blkA_liftA]; rfl

lemma liftA_sub (φ ψ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ) :
    liftA (φ - ψ) Z = liftA φ Z - liftA ψ Z :=
  blkA_ext fun c c' => by rw [map_sub, blkA_liftA, blkA_liftA, blkA_liftA]; rfl

lemma liftA_smul (k : ℂ) (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ) :
    liftA (k • φ) Z = k • liftA φ Z :=
  blkA_ext fun c c' => by rw [map_smul, blkA_liftA, blkA_liftA]; rfl

lemma liftA_id (Z : Matrix (α × β) (α × β) ℂ) : liftA LinearMap.id Z = Z :=
  blkA_ext fun c c' => by rw [blkA_liftA]; rfl

lemma liftA_zero (Z : Matrix (α × β) (α × β) ℂ) : liftA 0 Z = 0 :=
  blkA_ext fun c c' => by rw [blkA_liftA, map_zero]; rfl

lemma blkA_auxHom_mul (M : Matrix α α ℂ) (Z : Matrix (α × β) (α × β) ℂ) (c c' : β) :
    blkA c c' (auxHom α β M * Z) = M * blkA c c' Z := by
  ext a a'
  simp [blkA_apply, auxHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, Finset.sum_ite_eq]

lemma blkA_mul_auxHom (M : Matrix α α ℂ) (Z : Matrix (α × β) (α × β) ℂ) (c c' : β) :
    blkA c c' (Z * auxHom α β M) = blkA c c' Z * M := by
  ext a a'
  simp [blkA_apply, auxHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, Finset.sum_ite_eq']

lemma blkA_auxHom (M : Matrix α α ℂ) (c c' : β) :
    blkA c c' (auxHom α β M) = if c = c' then M else 0 := by
  ext a a'
  by_cases h : c = c' <;> simp [blkA_apply, auxHom_apply, kronecker_apply, Matrix.one_apply, h]

lemma blkA_mul_siteHom (W : Matrix β β ℂ) (Z : Matrix (α × β) (α × β) ℂ) (c c' : β) :
    blkA c c' (Z * siteHom α β W) = ∑ c'', W c'' c' • blkA c c'' Z := by
  ext a a'
  simp [blkA_apply, siteHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.sum_apply, ite_mul, mul_ite, Finset.sum_ite_eq', mul_comm]

lemma blkA_siteHom_mul (W : Matrix β β ℂ) (Z : Matrix (α × β) (α × β) ℂ) (c c' : β) :
    blkA c c' (siteHom α β W * Z) = ∑ c'', W c c'' • blkA c'' c' Z := by
  ext a a'
  simp [blkA_apply, siteHom_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.sum_apply, ite_mul, mul_ite, Finset.sum_ite_eq]

lemma liftA_mul_siteHom (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ)
    (W : Matrix β β ℂ) : liftA φ (Z * siteHom α β W) = liftA φ Z * siteHom α β W :=
  blkA_ext fun c c' => by
    rw [blkA_liftA, blkA_mul_siteHom, blkA_mul_siteHom, map_sum]
    simp only [map_smul, blkA_liftA]

lemma liftA_siteHom_mul (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × β) (α × β) ℂ)
    (W : Matrix β β ℂ) : liftA φ (siteHom α β W * Z) = siteHom α β W * liftA φ Z :=
  blkA_ext fun c c' => by
    rw [blkA_liftA, blkA_siteHom_mul, blkA_siteHom_mul, map_sum]
    simp only [map_smul, blkA_liftA]

lemma liftA_auxHom (φ : Module.End ℂ (Matrix α α ℂ)) (Y : Matrix α α ℂ) :
    liftA φ (auxHom α β Y) = auxHom α β (φ Y) :=
  blkA_ext fun c c' => by
    rw [blkA_liftA, blkA_auxHom, blkA_auxHom]
    split_ifs <;> simp

lemma hn_sq_blkA (Z : Matrix (α × β) (α × β) ℂ) :
    hn Z ^ 2 = ∑ c, ∑ c', hn (blkA c c' Z) ^ 2 := by
  rw [← hr_eq_hn, hr_sq_sum]
  simp_rw [← hr_eq_hn, hr_sq_sum, Fintype.sum_prod_type]
  show ∑ a, ∑ c, ∑ a', ∑ c', ‖Z (a, c) (a', c')‖ ^ 2
    = ∑ c, ∑ c', ∑ a, ∑ a', ‖Z (a, c) (a', c')‖ ^ 2
  refine Finset.sum_comm.trans (sum_congr rfl fun c _ => ?_)
  exact (sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

lemma hn_sq_auxHom (Y : Matrix α α ℂ) :
    hn (auxHom α β Y) ^ 2 = (Fintype.card β : ℝ) * hn Y ^ 2 := by
  rw [hn_sq, hn_sq, conjTranspose_auxHom, ← map_mul, auxHom_apply, trace_kronecker, trace_one]
  simp [mul_comm]

end Blocks

/-! ### Block decomposition of the gate conjugation -/

section Gate

/-- `‖Σ_ab F_ab e_ab‖^2 = d^{-1} Σ_ab ‖F_ab‖^2` for `F_ab` trivial on the site. -/
lemma hn_blk_sq {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ} [NeZero d]
    {U : MU (Matrix m m ℂ) (Fin d)} (hU : StarU U) {F : Fin d → Fin d → Matrix m m ℂ}
    (hF : U.CommF F) : hn (U.blk F) ^ 2 = (d : ℝ)⁻¹ * ∑ x, ∑ y, hn (F x y) ^ 2 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have hH : ∀ x z, U.Comm (∑ y, star (F y x) * F y z) := fun x z =>
    U.comm_sum _ fun y _ => U.comm_mul (star_comm hU (hF y x)) (hF y z)
  rw [hn_sq, ← star_eq_conjTranspose, star_blk hU hF, U.blk_mul hF]
  unfold MU.blk
  rw [trace_sum]
  simp_rw [trace_sum, U.trace_mul_E (hH _ _)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.card_fin, trace_sum]
  have hc : ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hc, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_sum]
  rw [← mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hn_sq, star_eq_conjTranspose]

/-- `[X,[X,M]] = Σ_ab K_ab(M) e_ab` for `M` trivial on the site. -/
lemma XX_blk {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} {L : GlRel A d s} {U : MU A (Fin d)}
    (hc : CommU L U) {M : A} (hM : U.Comm M) :
    Xop L U * (Xop L U * M - M * Xop L U) - (Xop L U * M - M * Xop L U) * Xop L U
      = U.blk (fun a b => Kg L a b M) := by
  rw [X_comm_eq hM]
  have h1 : Xop L U * U.blk (fun x y => L.g y x * M - M * L.g y x)
      = U.blk (fun x z => ∑ y, L.g y x * (L.g z y * M - M * L.g z y)) := by
    unfold Xop; rw [U.blk_mul (commF_N hc hM)]
  have h2 : U.blk (fun x y => L.g y x * M - M * L.g y x) * Xop L U
      = U.blk (fun x z => ∑ y, (L.g y x * M - M * L.g y x) * L.g z y) := by
    unfold Xop; rw [U.blk_mul (commF_gT hc)]
  rw [h1, h2, ← U.blk_sub]
  congr 1

variable {d t r : ℕ} [NeZero d]

/-- lem:onesite(i) in block form: `R_j^* Z R_j = Σ_ab (δ_ab Z - K_ab(Z)/(2W_0)) e_ab`. -/
lemma Phi_blk (j : Fin r) {Z : Matrix (Big d t r) (Big d t r) ℂ}
    (hZ : ((Fc d t r).U j).Comm Z) :
    (Fc d t r).Phi j Z = ((Fc d t r).U j).blk (fun a b => (if a = b then Z else 0)
      - ((2 : ℂ) * ((W0 t : ℝ) : ℂ))⁻¹ • Kg (Lc d t r) a b Z) := by
  rw [Frame.Phi_apply, Fc_R, Fc_U, ← star_eq_conjTranspose,
    R0_conj Lc_star (Uc_star j) (Lc_Uc j), XX_blk (Lc_Uc j) hZ]
  have e : (fun a b : Fin d => (if a = b then Z else 0)
      - ((2 : ℂ) * ((W0 t : ℝ) : ℂ))⁻¹ • Kg (Lc d t r) a b Z)
      = (fun a b => if a = b then Z else 0)
        - ((2 : ℂ) * ((W0 t : ℝ) : ℂ))⁻¹ • (fun a b => Kg (Lc d t r) a b Z) := by
    funext a b; simp
  rw [e, MU.blk_sub, MU.blk_smul, MU.blk_diag]

lemma Kg_Fc (Z : Matrix (Big d t r) (Big d t r) ℂ) (a b : Fin d) :
    Kg (Lc d t r) a b Z = liftA (KgL (symRep d t) a b) Z :=
  blkA_ext fun c c' => by
    rw [blkA_liftA, KgL_apply]
    show blkA c c' (Kg ((symRep d t).map (auxHom _ _)) a b Z) = _
    simp only [Kg_eq, adg, GlRel.map_g, map_sum, map_sub, blkA_auxHom_mul, blkA_mul_auxHom]

/-- `R_j^* Z R_j = Σ_ab (𝒱_ab ⊗ id)(Z) e_ab^{(j)}` for `Z` trivial on site `j`. -/
theorem Phi_Fc (j : Fin r) {Z : Matrix (Big d t r) (Big d t r) ℂ}
    (hZ : ((Fc d t r).U j).Comm Z) :
    (Fc d t r).Phi j Z = ((Fc d t r).U j).blk (fun a b => liftA (Vm a b) Z) := by
  rw [Phi_blk j hZ]
  congr 1; funext a b
  rw [Kg_Fc]
  unfold Vm
  rw [liftA_sub, liftA_smul]
  congr 1
  split_ifs
  · rw [liftA_id]
  · rw [liftA_zero]

lemma UE_Fc (j : Fin r) (a b : Fin d) :
    ((Fc d t r).U j).E a b = siteHom (SymIdx d t) (Cfg d r) ((siteMU j).E a b) := rfl

lemma comm_liftA (j : Fin r) (φ : Module.End ℂ (EA d t)) {Z : Matrix (Big d t r) (Big d t r) ℂ}
    (hZ : ((Fc d t r).U j).Comm Z) : ((Fc d t r).U j).Comm (liftA φ Z) := by
  intro a b
  rw [UE_Fc, ← liftA_mul_siteHom, ← liftA_siteHom_mul, ← UE_Fc, hZ a b]

lemma liftA_blk (j : Fin r) (φ : Module.End ℂ (EA d t))
    (F : Fin d → Fin d → Matrix (Big d t r) (Big d t r) ℂ) :
    liftA φ (((Fc d t r).U j).blk F) = ((Fc d t r).U j).blk (fun a b => liftA φ (F a b)) := by
  unfold MU.blk
  rw [map_sum]; refine sum_congr rfl fun a _ => ?_
  rw [map_sum]; refine sum_congr rfl fun b _ => ?_
  rw [UE_Fc, liftA_mul_siteHom]

end Gate

lemma sum_comm4 {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ι → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ c', f a b c c' = ∑ c, ∑ c', ∑ a, ∑ b, f a b c c' := by
  calc ∑ a, ∑ b, ∑ c, ∑ c', f a b c c' = ∑ a, ∑ c, ∑ c', ∑ b, f a b c c' :=
        sum_congr rfl fun a _ => Finset.sum_comm.trans (sum_congr rfl fun c _ => Finset.sum_comm)
    _ = ∑ c, ∑ c', ∑ a, ∑ b, f a b c c' :=
        Finset.sum_comm.trans (sum_congr rfl fun c _ => Finset.sum_comm)

/-! ### The sector weights -/

section Sector

variable {d t r : ℕ} [NeZero d]

/-- `secW Z l = ‖(Π_l ⊗ id) Z‖^2`. -/
def secW (Z : Matrix (Big d t r) (Big d t r) ℂ) (l : ℕ) : ℝ := hn (liftA (Pj d t l) Z) ^ 2

lemma secW_nonneg (Z : Matrix (Big d t r) (Big d t r) ℂ) (l : ℕ) : 0 ≤ secW Z l := by
  unfold secW; positivity

/-- **lem:sector-chain(i)**: `‖(Π_l ⊗ id) R_j^* Z R_j‖^2 = Σ_k p_kl ‖(Π_k ⊗ id) Z‖^2`
for `Z` trivial on the fresh site `j`. -/
theorem secW_Phi (hd : 2 ≤ d) (j : Fin r) {Z : Matrix (Big d t r) (Big d t r) ℂ}
    (hZ : ((Fc d t r).U j).Comm Z) (l : ℕ) :
    secW ((Fc d t r).Phi j Z) l = ∑ k ∈ range (t + 1), secW Z k * pkl d t k l := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold secW
  rw [Phi_Fc j hZ, liftA_blk]
  simp_rw [liftA_comp]
  rw [hn_blk_sq ((Fc d t r).hU j) (fun a b => comm_liftA j _ hZ)]
  simp_rw [hn_sq_blkA, blkA_liftA, LinearMap.comp_apply]
  rw [sum_comm4]
  simp_rw [law_V hd l, mul_sum]
  simp_rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  rw [(sum_congr rfl fun c _ => Finset.sum_comm).trans Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c' _ => ?_
  ring

end Sector

/-! ### Row sums, `p_01 = 0`, and `Π_0` -/

section Rows

variable {d t : ℕ}

/-- `𝒱` is isometric (unitarity of the gate): `Σ_ab ‖𝒱_ab Y‖^2 = d ‖Y‖^2`. -/
theorem sum_V_sq [NeZero d] (Y : EA d t) : ∑ a, ∑ b, hn (Vm a b Y) ^ 2 = (d : ℝ) * hn Y ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  set Z : Matrix (Big d t 1) (Big d t 1) ℂ := auxHom (SymIdx d t) (Cfg d 1) Y with hZdef
  have hZ : ((Fc d t 1).U 0).Comm Z := fun a b => by rw [UE_Fc]; exact aux_site_comm _ _
  have h := congrArg (· ^ 2) ((Fc d t 1).hn_Phi 0 Z)
  rw [Phi_Fc 0 hZ, hn_blk_sq ((Fc d t 1).hU 0) (fun a b => comm_liftA 0 _ hZ)] at h
  simp_rw [hZdef, liftA_auxHom, hn_sq_auxHom] at h
  have hcard : (Fintype.card (Cfg d 1) : ℝ) = d := by simp [Cfg]
  rw [hcard] at h
  have e : ∑ a, ∑ b, (d : ℝ) * hn (Vm (t := t) a b Y) ^ 2 = d * ∑ a, ∑ b, hn (Vm a b Y) ^ 2 := by
    simp_rw [mul_sum]
  rw [e, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at h
  exact h

/-- **lem:sector-chain(i)**: `Σ_l p_kl = 1`. -/
theorem pkl_row (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ t) :
    ∑ l ∈ range (t + 1), pkl d t k l = 1 := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set Y := (symRep d t).g (i1 hd) (iD hd) ^ k
  have hY := hw_mem_Hs (t := t) hd k
  have hpos : 0 < hn Y ^ 2 := hn_hw_pos (t := t) hd hk
  have hPk : ∀ k', Pj d t k' Y = if k = k' then Y else 0 := fun k' => Pj_Hs hd1 hk hY
  have h1 : ∀ l, ∑ a, ∑ b, hn (Pj d t l (Vm a b Y)) ^ 2 = d * (pkl d t k l * hn Y ^ 2) := by
    intro l
    rw [law_V hd l, sum_eq_single k]
    · rw [hPk, if_pos rfl]
    · intro k' _ hk'; rw [hPk, if_neg (Ne.symm hk')]; simp [hn]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have h2 : ∑ l ∈ range (t + 1), ∑ a, ∑ b, hn (Pj d t l (Vm a b Y)) ^ 2 = d * hn Y ^ 2 := by
    rw [Finset.sum_comm.trans (sum_congr rfl fun a _ => Finset.sum_comm), ← sum_V_sq Y]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => (hn_sq_Pj hd _).symm
  simp_rw [h1, ← mul_sum, ← sum_mul] at h2
  have h3 : (d * hn Y ^ 2) * ∑ l ∈ range (t + 1), pkl d t k l = (d * hn Y ^ 2) * 1 := by
    linear_combination h2
  exact mul_left_cancel₀ (by positivity) h3

lemma pkl01 (hd : 2 ≤ d) : pkl d t 0 1 = 0 := by
  rw [pkl_eq (by omega) (Nat.zero_le t) (by omega)]
  have : mu d t 0 1 = 0 := by unfold mu cjR; simp
  rw [this]; simp

lemma trace_cas (Y : EA d t) : trace ((symRep d t).cas Y) = 0 := by
  rw [cas_eq_sum, trace_smul, trace_sum]
  simp only [trace_sum, adg, trace_sub, trace_mul_comm ((symRep d t).g _ _), sub_self,
    sum_const_zero, smul_zero]

/-- `Π_0 X = (Tr X / dim Aux_t) 1`. -/
theorem Pj0_eq (hd : 2 ≤ d) (X : EA d t) :
    Pj d t 0 X = ((Fintype.card (SymIdx d t) : ℂ)⁻¹ * trace X) • (1 : EA d t) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have h1 : (1 : EA d t) ∈ Hs d t 0 := mem_Hs.mpr (by rw [GlRel.cas_one, cj_zero, zero_smul])
  have hinv : ∀ a b : Fin d, ∀ Y ∈ Submodule.span ℂ {(1 : EA d t)},
      adg (symRep d t) a b Y ∈ Submodule.span ℂ {(1 : EA d t)} := by
    intro a b Y hY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hY
    rw [adg_smul]
    have : adg (symRep d t) a b 1 = 0 := by simp [adg]
    rw [this, smul_zero]; exact Submodule.zero_mem _
  have hspan : Submodule.span ℂ {(1 : EA d t)} = Hs d t 0 := by
    rcases (Kpz.Inputs.endSym hd t).irred 0 (Nat.zero_le t) (Submodule.span ℂ {1})
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h1) hinv with h | h
    · exfalso
      have : (1 : EA d t) ∈ Submodule.span ℂ {1} := Submodule.mem_span_singleton_self 1
      rw [h, Submodule.mem_bot] at this
      exact one_ne_zero this
    · exact h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Pj_mem hd 0 X)
  have htr : trace X = c * Fintype.card (SymIdx d t) := by
    conv_lhs => rw [← sum_Pj hd X]
    rw [trace_sum, Finset.sum_eq_single 0]
    · rw [← hc, trace_smul, trace_one, smul_eq_mul]
    · intro k _ hk
      have h := congrArg trace (mem_Hs.mp (Pj_mem hd k X))
      rw [trace_cas, trace_smul, smul_eq_mul] at h
      have hck : cj d k ≠ 0 := cj_zero (d := d) ▸ cj_ne hd1 hk
      exact (mul_eq_zero.mp h.symm).resolve_left hck
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hcard : (Fintype.card (SymIdx d t) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hc, htr, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end Rows

section Weights

variable {d t r : ℕ} [NeZero d]

/-- `(Π_0 ⊗ id) Z = 1 ⊗ τ_A(Z)`. -/
theorem liftA_Pj0 (hd : 2 ≤ d) (Z : Matrix (Big d t r) (Big d t r) ℂ) :
    liftA (Pj d t 0) Z = siteHom (SymIdx d t) (Cfg d r) (ptrA Z) := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [liftA_apply, Pj0_eq hd]
  by_cases h : a = a'
  · subst h
    simp [blkA_apply, siteHom_apply, kronecker_apply, ptrA, trace, Matrix.smul_apply]
  · simp [blkA_apply, siteHom_apply, kronecker_apply, ptrA, Matrix.one_apply, h]

lemma secW_zero (hd : 2 ≤ d) (Z : Matrix (Big d t r) (Big d t r) ℂ) :
    secW Z 0 = hn ((Fc d t r).V.ptr Z) ^ 2 := by
  unfold secW; rw [liftA_Pj0 hd, Vptr_eq]

lemma secW_sum (hd : 2 ≤ d) (Z : Matrix (Big d t r) (Big d t r) ℂ) :
    hn Z ^ 2 = ∑ l ∈ range (t + 1), secW Z l := by
  have hd1 : 1 ≤ d := by omega
  have e : ∀ l, secW Z l = ∑ c, ∑ c', hn (Pj d t l (blkA c c' Z)) ^ 2 := fun l => by
    unfold secW; rw [hn_sq_blkA]; simp_rw [blkA_liftA]
  simp_rw [e]
  rw [hn_sq_blkA]
  refine (sum_congr rfl fun c _ => sum_congr rfl fun c' _ => hn_sq_Pj hd _).trans ?_
  exact (sum_congr rfl fun c _ => Finset.sum_comm).trans Finset.sum_comm

/-- One step of the sector chain. -/
def stepP (d t : ℕ) (π : ℕ → ℝ) : ℕ → ℝ := fun l => ∑ k ∈ range (t + 1), π k * pkl d t k l

lemma conjL_append {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]
    [DecidableEq n] (F : Frame ι d r n) (l l' : List (Fin r)) (Y : Matrix ι ι ℂ) :
    F.conjL (l ++ l') Y = F.conjL l' (F.conjL l Y) := by
  induction l generalizing Y with
  | nil => rfl
  | cons j l ih => rw [List.cons_append, Frame.conjL_cons, ih, Frame.conjL_cons]

lemma hn_conjL {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]
    [DecidableEq n] (F : Frame ι d r n) (l : List (Fin r)) (Y : Matrix ι ι ℂ) :
    hn (F.conjL l Y) = hn Y := by
  induction l generalizing Y with
  | nil => rfl
  | cons j l ih => rw [Frame.conjL_cons, ih, F.hn_Phi]

lemma comm_conjL {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]
    [DecidableEq n] (F : Frame ι d r n) {j : Fin r} (l : List (Fin r)) (hj : j ∉ l)
    {Y : Matrix ι ι ℂ} (hY : (F.U j).Comm Y) : (F.U j).Comm (F.conjL l Y) := by
  induction l generalizing Y with
  | nil => exact hY
  | cons k l ih =>
    rw [Frame.conjL_cons]
    have hjk : j ≠ k := fun h => hj (h ▸ List.mem_cons_self ..)
    exact ih (fun h => hj (List.mem_cons_of_mem _ h)) ((F.U j).comm_mul
      ((F.U j).comm_mul (F.comm_Rs hjk) hY) (F.comm_R hjk))

/-- Iterating lem:sector-chain(i) over fresh sites. -/
theorem secW_conjL (hd : 2 ≤ d) :
    ∀ (l : List (Fin r)) (Z : Matrix (Big d t r) (Big d t r) ℂ), l.Nodup →
      (∀ j ∈ l, ((Fc d t r).U j).Comm Z) →
      secW ((Fc d t r).conjL l Z) = (stepP d t)^[l.length] (secW Z)
  | [], Z, _, _ => rfl
  | j :: l, Z, hnd, hZ => by
    rw [Frame.conjL_cons, List.length_cons, Function.iterate_succ_apply]
    have hPhi : secW ((Fc d t r).Phi j Z) = stepP d t (secW Z) :=
      funext fun l' => secW_Phi hd j (hZ j List.mem_cons_self) l'
    rw [← hPhi]
    have hj := (List.nodup_cons.mp hnd).1
    refine secW_conjL hd l _ (List.nodup_cons.mp hnd).2 fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    rw [Frame.Phi_apply]
    exact ((Fc d t r).U k).comm_mul (((Fc d t r).U k).comm_mul ((Fc d t r).comm_Rs hkj)
      (hZ k (List.mem_cons_of_mem _ hk))) ((Fc d t r).comm_R hkj)

end Weights

end Kpz.Rows.Finite
