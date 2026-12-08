import Kpz.LaxFamily.OneSite

/-!
# The sector chain of a gate `R_s(0)`: row sums and off-diagonal scaling

Two general facts about the sector chain `p_jl` of eq:pjl used in the proof of
lem:wedge-sector.

* `pjl_row_sum`: for a unitary gate `R`, `Σ_l p_jl = h_j^{-1} Σ_{a,a'} ‖Π_j e_{aa'}‖²`, which
  does not depend on `R` ("rows sum to 1 … whose proof uses only that 𝒱 is an equivariant
  isometry", proof of lem:wedge-sector). Proof: the `Π_l ⊗ id` are orthogonal projections summing to the
  identity, and `Y ↦ R^*(Y ⊗ 1)R` is an isometry.
* `pjl_offdiag`: for a Lax family with `Z_s² = W_s`, every sector decomposition and `j ≠ l`,
  `p_jl = κ_X⁴ c_V / (16 W_s²) · Q_jl`, where `Q_jl = Qsec` depends only on the auxiliary
  representation and the projections (proof of lem:wedge-sector): with `𝒱(Y) = R_s(0)^*(Y ⊗ 1)R_s(0)`,
  `(Π_l ⊗ id) 𝒱(Y) = -(κ_X²/(4W_s)) Σ_e A_e(Y) ⊗ D^e` for `Y ∈ ℋ_j`, where
  `A_e(Y) = i Σ_{b,c} f_bce Π_l(S^b J^c Y)`, `J^c Y = [T^c, Y]`, `S^b M = {T^b, M}`, and the
  `D^e` are orthogonal with `τ_V(D^e D^e) = c_V`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### `φ ⊗ id` -/

section LiftL

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The `(x, x')` block of a matrix on `ℂ^α ⊗ ℂ^κ`. -/
def blkM (Z : Matrix (α × κ) (α × κ) ℂ) (x x' : κ) : Matrix α α ℂ :=
  Matrix.of fun a a' => Z (a, x) (a', x')

lemma liftL_apply (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × κ) (α × κ) ℂ)
    (i i' : α × κ) : liftL φ Z i i' = φ (blkM Z i.2 i'.2) i.1 i'.1 := rfl

lemma blkM_add (Z Z' : Matrix (α × κ) (α × κ) ℂ) (x x' : κ) :
    blkM (Z + Z') x x' = blkM Z x x' + blkM Z' x x' := by ext; rfl

lemma blkM_smul (c : ℂ) (Z : Matrix (α × κ) (α × κ) ℂ) (x x' : κ) :
    blkM (c • Z) x x' = c • blkM Z x x' := by ext; rfl

lemma blkM_kron (M : Matrix α α ℂ) (N : Matrix κ κ ℂ) (x x' : κ) :
    blkM (M ⊗ₖ N) x x' = N x x' • M := by
  ext a a'
  simp only [blkM, of_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- `φ ⊗ id` as a linear map. -/
def liftLin (φ : Module.End ℂ (Matrix α α ℂ)) :
    Matrix (α × κ) (α × κ) ℂ →ₗ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun := liftL φ
  map_add' Z Z' := by
    ext i i'
    simp only [liftL_apply, blkM_add, map_add, Matrix.add_apply]
  map_smul' c Z := by
    ext i i'
    simp only [liftL_apply, blkM_smul, map_smul, Matrix.smul_apply, RingHom.id_apply]

lemma liftLin_apply (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × κ) (α × κ) ℂ) :
    liftLin φ Z = liftL φ Z := rfl

lemma liftL_kron (φ : Module.End ℂ (Matrix α α ℂ)) (M : Matrix α α ℂ) (N : Matrix κ κ ℂ) :
    liftL φ (M ⊗ₖ N) = φ M ⊗ₖ N := by
  ext ⟨i, x⟩ ⟨i', x'⟩
  rw [liftL_apply, blkM_kron, map_smul, kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma liftL_id (Z : Matrix (α × κ) (α × κ) ℂ) : liftL LinearMap.id Z = Z := by
  ext ⟨i, x⟩ ⟨i', x'⟩; rfl

lemma sum4_rot {β γ : Type*} [Fintype β] [Fintype γ] (G : β → γ → β → γ → ℝ) :
    ∑ i, ∑ y, ∑ j, ∑ y', G i y j y' = ∑ y', ∑ y, ∑ i, ∑ j, G i y j y' :=
  calc _ = ∑ i, ∑ y, ∑ y', ∑ j, G i y j y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y, ∑ i, ∑ y', ∑ j, G i y j y' := Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ i, ∑ j, G i y j y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum3_rot {β γ δ M : Type*} [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (F : β → γ → δ → M) : ∑ l, ∑ a, ∑ a', F l a a' = ∑ a, ∑ a', ∑ l, F l a a' :=
  calc _ = ∑ a, ∑ l, ∑ a', F l a a' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum3_rev {β γ δ M : Type*} [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (F : β → γ → δ → M) : ∑ c, ∑ b, ∑ e, F c b e = ∑ e, ∑ b, ∑ c, F c b e :=
  calc _ = ∑ c, ∑ e, ∑ b, F c b e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ c, ∑ b, F c b e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The Hilbert–Schmidt norm of `(φ ⊗ id) Z` as a sum over blocks. -/
lemma re_trace_liftL (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × κ) (α × κ) ℂ) :
    (trace ((liftL φ Z)ᴴ * liftL φ Z)).re
      = ∑ x, ∑ x', (trace ((φ (blkM Z x x'))ᴴ * φ (blkM Z x x'))).re := by
  rw [re_trace_conjTranspose_mul_self]
  simp_rw [re_trace_conjTranspose_mul_self]
  simp only [Fintype.sum_prod_type, liftL_apply]
  exact sum4_rot (fun i y j y' => Complex.normSq (φ (blkM Z y' y) j i))

end LiftL

/-! ### Row sums -/

section Row

variable {N : ℕ} {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- Pythagoras for a sector decomposition. -/
lemma sec_pyth {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T) (Y : Matrix α α ℂ) :
    ∑ l, (trace ((Sec.P l Y)ᴴ * Sec.P l Y)).re = (trace (Yᴴ * Y)).re := by
  have h : ∀ l, trace ((Sec.P l Y)ᴴ * Sec.P l Y) = trace (Yᴴ * Sec.P l Y) := by
    intro l
    rw [Sec.selfadj, ← LinearMap.comp_apply, Sec.idem]
  simp_rw [h]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← LinearMap.sum_apply, Sec.sum,
    LinearMap.id_apply]

/-- Pythagoras for `Π_l ⊗ id`. -/
lemma sec_pyth_liftL {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T)
    (Z : Matrix (α × κ) (α × κ) ℂ) :
    ∑ l, (trace ((liftL (Sec.P l) Z)ᴴ * liftL (Sec.P l) Z)).re = (trace (Zᴴ * Z)).re := by
  simp_rw [re_trace_liftL]
  rw [Finset.sum_comm]
  conv_rhs => rw [← liftL_id Z, re_trace_liftL]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  exact sec_pyth Sec _

/-- Rows of the sector chain of a unitary gate: `Σ_l p_jl = h_j^{-1} Σ_{a,a'} ‖Π_j e_{aa'}‖²`,
independent of the gate (proof of lem:wedge-sector). -/
lemma pjl_row_sum [Nonempty κ] {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T)
    (R : Matrix (α × κ) (α × κ) ℂ) (hR : R * Rᴴ = 1) (j : Fin (Sec.k + 1)) :
    ∑ l, LaxData.pjl R (Sec.P j) (Sec.P l)
      = ((Module.finrank ℂ (LinearMap.range (Sec.P j)) : ℝ))⁻¹
        * ∑ a, ∑ a', (trace ((Sec.P j (Matrix.single a a' 1))ᴴ
            * Sec.P j (Matrix.single a a' 1))).re := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hiso : ∀ Y : Matrix α α ℂ, (trace ((Rᴴ * (Y ⊗ₖ 1) * R)ᴴ * (Rᴴ * (Y ⊗ₖ 1) * R))).re
      = (Fintype.card κ : ℝ) * (trace (Yᴴ * Y)).re := by
    intro Y
    have e : (Rᴴ * (Y ⊗ₖ 1) * R)ᴴ * (Rᴴ * (Y ⊗ₖ 1) * R)
        = Rᴴ * ((Yᴴ * Y) ⊗ₖ (1 : Matrix κ κ ℂ)) * R := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R (Rᴴ), hR, Matrix.one_mul, ← Matrix.mul_assoc (Yᴴ ⊗ₖ 1),
        ← mul_kronecker_mul, Matrix.one_mul]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul, trace_kronecker, trace_one]
    simp [Complex.mul_re, mul_comm]
  unfold LaxData.pjl
  rw [← Finset.mul_sum, sum3_rot]
  simp_rw [sec_pyth_liftL, hiso, ← Finset.mul_sum]
  rw [mul_assoc, ← mul_assoc ((Fintype.card κ : ℝ))⁻¹, inv_mul_cancel₀ hκ, one_mul]

end Row

/-! ### Off-diagonal entries -/

section Off

variable {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α]

/-- `A_e(Y) = i Σ_{b,c} f_bce Π(S^b J^c Y)` (proof of lem:wedge-sector). -/
def Asec (A : Rep S.𝔤 α) (P : Module.End ℂ (Matrix α α ℂ)) (Y : Matrix α α ℂ) (e : Fin N) :
    Matrix α α ℂ :=
  Complex.I • ∑ b, ∑ c, (S.𝔤.f b c e : ℂ)
    • P (A.T b * adM (A.T c) Y + adM (A.T c) Y * A.T b)

/-- `Q_jl = h_j^{-1} Σ_{a,a'} Σ_e ‖A_e(Π_j e_{aa'})‖²`, built from the auxiliary representation
and the projections only. -/
def Qsec (A : Rep S.𝔤 α) (Pj Pl : Module.End ℂ (Matrix α α ℂ)) : ℝ :=
  ((Module.finrank ℂ (LinearMap.range Pj) : ℝ))⁻¹
    * ∑ a, ∑ a', ∑ e, (trace ((Asec A Pl (Pj (Matrix.single a a' 1)) e)ᴴ
        * Asec A Pl (Pj (Matrix.single a a' 1)) e)).re

lemma adM_apply'' (T Y : Matrix α α ℂ) : adM T Y = T * Y - Y * T := rfl

/-- `[X, Y ⊗ 1] = Σ_c [T^c, Y] ⊗ D^c`. -/
lemma comm_Xof_kron_one' (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :
    Xof A * (Y ⊗ₖ 1) - (Y ⊗ₖ 1) * Xof A = ∑ c, adM (A.T c) Y ⊗ₖ S.V.T c := by
  unfold Xof
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← sub_kron]
  rfl

/-- `[X, M ⊗ D^c] = Σ_b (T^b M ⊗ D^b D^c - M T^b ⊗ D^c D^b)`. -/
lemma comm_Xof_kron (A : Rep S.𝔤 α) (M : Matrix α α ℂ) (c : Fin N) :
    Xof A * (M ⊗ₖ S.V.T c) - (M ⊗ₖ S.V.T c) * Xof A
      = ∑ b, ((A.T b * M) ⊗ₖ (S.V.T b * S.V.T c) - (M * A.T b) ⊗ₖ (S.V.T c * S.V.T b)) := by
  unfold Xof
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The split `x ⊗ p - y ⊗ q = ½ (x + y) ⊗ (p - q) + ½ (x - y) ⊗ (p + q)`. -/
lemma kron_split {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (x y : Matrix β β ℂ) (p q : Matrix γ γ ℂ) :
    x ⊗ₖ p - y ⊗ₖ q
      = (1 / 2 : ℂ) • ((x + y) ⊗ₖ (p - q)) + (1 / 2 : ℂ) • ((x - y) ⊗ₖ (p + q)) := by
  simp only [add_kronecker, Matrix.kronecker_add, sub_kron, kron_sub]
  module

/-- `(Π ⊗ id)[X, [X, Y ⊗ 1]] = ½ Σ_e A_e(Y) ⊗ D^e` when `Π Y = 0` and `Π` is equivariant
(proof of lem:wedge-sector: the anticommutator terms `J^b J^c Y ⊗ {D^b, D^c}` are killed by `Π`). -/
lemma liftL_dcomm (A : Rep S.𝔤 α) (P : Module.End ℂ (Matrix α α ℂ))
    (hP : ∀ b, P ∘ₗ adM (A.T b) = adM (A.T b) ∘ₗ P) (Y : Matrix α α ℂ) (hY : P Y = 0) :
    liftL P (Xof A * (Xof A * (Y ⊗ₖ 1) - (Y ⊗ₖ 1) * Xof A)
        - (Xof A * (Y ⊗ₖ 1) - (Y ⊗ₖ 1) * Xof A) * Xof A)
      = (1 / 2 : ℂ) • ∑ e, Asec A P Y e ⊗ₖ S.V.T e := by
  have hJJ : ∀ b c, P (adM (A.T b) (adM (A.T c) Y)) = 0 := by
    intro b c
    rw [← LinearMap.comp_apply P, hP b, LinearMap.comp_apply, ← LinearMap.comp_apply P, hP c,
      LinearMap.comp_apply, hY, map_zero, map_zero]
  rw [comm_Xof_kron_one', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [comm_Xof_kron]
  have hterm : ∀ b c, liftL P ((A.T b * adM (A.T c) Y) ⊗ₖ (S.V.T b * S.V.T c)
        - (adM (A.T c) Y * A.T b) ⊗ₖ (S.V.T c * S.V.T b))
      = (1 / 2 : ℂ) • ∑ e, (Complex.I * (S.𝔤.f b c e : ℂ))
          • (P (A.T b * adM (A.T c) Y + adM (A.T c) Y * A.T b) ⊗ₖ S.V.T e) := by
    intro b c
    rw [kron_split, ← liftLin_apply, map_add, map_smul, map_smul, liftLin_apply, liftLin_apply,
      liftL_kron, liftL_kron, ← adM_apply'' (A.T b) (adM (A.T c) Y), hJJ, zero_kronecker,
      smul_zero, add_zero, S.V.comm, kronecker_smul, kron_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [kronecker_smul, smul_smul]
  have hsum : liftL P (∑ c, ∑ b, ((A.T b * adM (A.T c) Y) ⊗ₖ (S.V.T b * S.V.T c)
        - (adM (A.T c) Y * A.T b) ⊗ₖ (S.V.T c * S.V.T b)))
      = ∑ c, ∑ b, liftL P ((A.T b * adM (A.T c) Y) ⊗ₖ (S.V.T b * S.V.T c)
        - (adM (A.T c) Y * A.T b) ⊗ₖ (S.V.T c * S.V.T b)) := by
    rw [← liftLin_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum]; rfl
  rw [hsum]
  simp_rw [hterm]
  unfold Asec
  simp only [Finset.smul_sum, smul_kronecker, sum_kron]
  refine (sum3_rev _).trans ?_
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_smul]

/-- `‖Σ_e A_e ⊗ D^e‖² = n c_V Σ_e ‖A_e‖²` by the orthogonality of the `D^e`. -/
lemma re_trace_sum_kron (B : Fin N → Matrix α α ℂ) :
    (trace ((∑ e, B e ⊗ₖ S.V.T e)ᴴ * ∑ e, B e ⊗ₖ S.V.T e)).re
      = (n : ℝ) * S.V.cT * ∑ e, (trace ((B e)ᴴ * B e)).re := by
  have htr : ∀ e e', trace (S.V.T e * S.V.T e') = if e = e' then ((n : ℝ) * S.V.cT : ℂ) else 0 := by
    intro e e'
    have h := S.V.trace_orth e e'
    unfold ntr at h
    rw [Fintype.card_fin] at h
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := S.two_le; omega)
    split_ifs at h ⊢ with hee
    · field_simp at h; push_cast; linear_combination h
    · rcases (by simpa using h : n = 0 ∨ trace (S.V.T e * S.V.T e') = 0) with h0 | h0
      · have := S.two_le; omega
      · exact h0
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
  simp_rw [Finset.mul_sum, conjTranspose_kronecker, S.V.herm, ← mul_kronecker_mul, trace_sum,
    trace_kronecker, htr]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Complex.mul_re]
  ring

/-- **Off-diagonal entries of the sector chain** (proof of lem:wedge-sector): for `Z_s² = W_s > 0` and
`j ≠ l`, `p_jl = κ_X⁴ c_V/(16 W_s²) · Q_jl`. -/
lemma pjl_offdiag {ι : ℕ → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (F : LaxData S ι) (s : ℕ) (hW : 0 < F.W s) (hZ : F.Z s * F.Z s = (F.W s : ℂ) • 1)
    (Sec : LaxData.Sectors (F.aux s).T) (j l : Fin (Sec.k + 1)) (hjl : j ≠ l) :
    LaxData.pjl (F.R s 0) (Sec.P j) (Sec.P l)
      = F.κX ^ 4 * S.V.cT / (16 * F.W s ^ 2) * Qsec (F.aux s) (Sec.P j) (Sec.P l) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := S.two_le; omega)
  have hWc : (F.W s : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hV : ∀ Y : Matrix (ι s) (ι s) ℂ, Sec.P l Y = 0 →
      liftL (Sec.P l) ((F.R s 0)ᴴ * (Y ⊗ₖ 1) * F.R s 0)
        = ((-(F.κX ^ 2) / (4 * F.W s) : ℝ) : ℂ) • ∑ e, Asec (F.aux s) (Sec.P l) Y e ⊗ₖ S.V.T e := by
    intro Y hY
    have h1 := conj_Rof (F.aux s) F.κX (F.c s) (F.W s) 0 (by simpa using hW) (Y ⊗ₖ 1)
    rw [sandwich (Zof (F.aux s) F.κX (F.c s)) _ 0 (F.W s) hZ] at h1
    change (F.R s 0)ᴴ * _ * F.R s 0 = _ at h1
    rw [h1]
    have hdc : ∀ M : Matrix (ι s × Fin n) (ι s × Fin n) ℂ,
        Zof (F.aux s) F.κX (F.c s) * (Zof (F.aux s) F.κX (F.c s) * M - M * Zof (F.aux s) F.κX (F.c s))
          - (Zof (F.aux s) F.κX (F.c s) * M - M * Zof (F.aux s) F.κX (F.c s)) * Zof (F.aux s) F.κX (F.c s)
        = ((F.κX : ℂ) * F.κX) • (Xof (F.aux s) * (Xof (F.aux s) * M - M * Xof (F.aux s))
          - (Xof (F.aux s) * M - M * Xof (F.aux s)) * Xof (F.aux s)) := by
      intro M
      rw [Zof_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_smul]
      module
    rw [hdc]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [← liftLin_apply, map_smul, map_sub, map_smul, map_smul, map_smul, liftLin_apply,
      liftLin_apply, liftL_kron, hY, zero_kronecker, liftL_dcomm (F.aux s) (Sec.P l) (Sec.equivariant l) Y hY]
    match_scalars
    field_simp
    ring
  unfold LaxData.pjl Qsec
  rw [Fintype.card_fin]
  have hV' : ∀ a a', liftL (Sec.P l) ((F.R s 0)ᴴ * (Sec.P j (Matrix.single a a' 1) ⊗ₖ 1)
      * F.R s 0) = ((-(F.κX ^ 2) / (4 * F.W s) : ℝ) : ℂ)
        • ∑ e, Asec (F.aux s) (Sec.P l) (Sec.P j (Matrix.single a a' 1)) e ⊗ₖ S.V.T e := by
    intro a a'
    refine hV _ ?_
    rw [← LinearMap.comp_apply, Sec.orth l j (Ne.symm hjl), LinearMap.zero_apply]
  simp_rw [hV', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, re_trace_sum_kron]
  simp_rw [← Finset.mul_sum]
  field_simp
  ring

end Off

end Kpz.LaxFamily
