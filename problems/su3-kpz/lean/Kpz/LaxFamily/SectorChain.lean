import Kpz.LaxFamily.SectorScale
import Kpz.Rows.Fibre
import Kpz.Rows.RowK

/-!
# The sector chain of a gate and prop:absorption for every Lax family

Let `R` be a unitary gate on `Aux ⊗ ℂ^κ` commuting with `T^b ⊗ 1 + 1 ⊗ D^b` (for a Lax family:
`R_s(0)`, `T^b = π_s(T^b)`, `D^b = π_V(T^b)`, `lax_R_equivariant`), and let `Π_j` be a sector
decomposition of `End(Aux)` as in (R5) (`LaxData.Sectors`).

* `sector_law`: **lem:sector-chain(i)** for one block,
  `‖(Π_l ⊗ id) R^*(M ⊗ 1)R‖² = |κ| Σ_j p_jl ‖Π_j M‖²` (unnormalized Hilbert–Schmidt norms), with
  `p_jl` of eq:pjl (`LaxData.pjl`). The proof is the manuscript's: `𝒱^*(Π_l ⊗ id)𝒱`,
  `𝒱(M) = R^*(M ⊗ 1)R`, is equivariant, hence a scalar on each sector and zero between
  different sectors (`LaxData.Sectors.scalar`, Schur's lemma from the fields `irred`, `inequiv`).
* `pjl_nonneg`, `pjl_row_one`, `pjl_zero_left`: **lem:sector-chain(ii)**: `p` is a stochastic
  matrix with `0` absorbing; `LaxData.Sectors.liftL_zero`: `(Π_0 ⊗ id)Z = 1 ⊗ τ_A(Z)`.
* `sector_law_site`: the law at a fresh site of `Aux ⊗ (ℂ^d)^{⊗n}`: if `Y` acts trivially on
  site `j`, the sector weights `‖(Π_l ⊗ id)·‖²` of `R_j^* Y R_j` are those of `Y` multiplied by
  `p`.
* `absorbs_of_supersolution`: **prop:absorption** from a supersolution `0 ≤ m ≤ M` of the
  first-step inequalities of the chain: `Gate.Absorbs √2 ((log 2)/2) (2M+1)`
  (`Kpz.Rows.Finite.Chain.decay_evolve`).
* `lax_absorbs`: **prop:absorption for every Lax family**, from (R5): `C = √2`,
  `c = log 2/(2(2 C_abs + 1))`, `L_s = (s+1)² log(2+s)` (proof of thm:lax-family, paragraph on
  sec:rows); `lax_rows`: the zero-rapidity rows and their adjoints are fibred at every `k`
  (cor:localize-step), and **cor:row-unitary** for every Lax family.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-! ### Blocks -/

lemma blkM_liftL (φ : Module.End ℂ (Matrix α α ℂ)) (Z : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (liftL φ Z) c c' = φ (blkM Z c c') := by
  ext a a'; rfl

lemma blkM_ext {Z Z' : Matrix (α × κ) (α × κ) ℂ} (h : ∀ c c', blkM Z c c' = blkM Z' c c') :
    Z = Z' := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  exact congrFun (congrFun (h c c') a) a'

lemma blkM_sub (Z Z' : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (Z - Z') c c' = blkM Z c c' - blkM Z' c c' := by ext a a'; rfl

/-- `tr(X^* Y) = Σ_{c,c'} tr(X_{cc'}^* Y_{cc'})`. -/
lemma trace_blkM (X Y : Matrix (α × κ) (α × κ) ℂ) :
    trace (Xᴴ * Y) = ∑ c, ∑ c', trace ((blkM X c c')ᴴ * blkM Y c c') := by
  rw [show (∑ c : κ, ∑ c' : κ, trace ((blkM X c c')ᴴ * blkM Y c c'))
      = ∑ c' : κ, ∑ c : κ, trace ((blkM X c c')ᴴ * blkM Y c c') from Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, blkM,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c' _ => ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact Finset.sum_comm

lemma hn_sq_blkM (Z : Matrix (α × κ) (α × κ) ℂ) :
    hn Z ^ 2 = ∑ c, ∑ c', hn (blkM Z c c') ^ 2 := by
  rw [hn_sq, trace_blkM, Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun c' _ => (hn_sq _).symm

lemma blkM_kron_mul (M : Matrix α α ℂ) (Z : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) c c' = M * blkM Z c c' := by
  ext a a'; simp only [blkM, Matrix.of_apply]; rw [kron1_mul_apply, Matrix.mul_apply]; rfl

lemma blkM_mul_kron (M : Matrix α α ℂ) (Z : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (Z * (M ⊗ₖ (1 : Matrix κ κ ℂ))) c c' = blkM Z c c' * M := by
  ext a a'; simp only [blkM, Matrix.of_apply]; rw [mul_kron1_apply, Matrix.mul_apply]; rfl

lemma blkM_onekron_mul (D : Matrix κ κ ℂ) (Z : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (((1 : Matrix α α ℂ) ⊗ₖ D) * Z) c c' = ∑ y, D c y • blkM Z y c' := by
  ext a a'
  simp only [blkM, Matrix.of_apply, onekron_mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

lemma blkM_mul_onekron (D : Matrix κ κ ℂ) (Z : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (Z * ((1 : Matrix α α ℂ) ⊗ₖ D)) c c' = ∑ y, D y c' • blkM Z c y := by
  ext a a'
  simp only [blkM, Matrix.of_apply, mul_onekron_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-! ### Traces -/

lemma trace_eq_card_mul_trR (Z : Matrix (α × κ) (α × κ) ℂ) :
    trace Z = (Fintype.card κ : ℂ) * trace (trR Z) := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp [Matrix.trace]
  · have hc : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Matrix.trace, Matrix.diag_apply, trR_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma trace_kron_mul (M : Matrix α α ℂ) (Y : Matrix (α × κ) (α × κ) ℂ) :
    trace ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y) = (Fintype.card κ : ℂ) * trace (M * trR Y) := by
  rw [trace_eq_card_mul_trR, trR_kron_mul]

/-! ### Sectors: self-adjointness and Schur's lemma -/

section Sec

variable {N : ℕ} {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T)

lemma LaxData.Sectors.P_idem (j : Fin (Sec.k + 1)) (x : Matrix α α ℂ) : Sec.P j (Sec.P j x) = Sec.P j x :=
  LinearMap.congr_fun (Sec.idem j) x

lemma LaxData.Sectors.P_orth {j l : Fin (Sec.k + 1)} (h : j ≠ l) (x : Matrix α α ℂ) :
    Sec.P j (Sec.P l x) = 0 :=
  LinearMap.congr_fun (Sec.orth j l h) x

lemma LaxData.Sectors.P_adM (j : Fin (Sec.k + 1)) (b : Fin N) (x : Matrix α α ℂ) :
    Sec.P j (adM (T b) x) = adM (T b) (Sec.P j x) :=
  LinearMap.congr_fun (Sec.equivariant j b) x

lemma LaxData.Sectors.sum_apply (x : Matrix α α ℂ) : ∑ j, Sec.P j x = x := by
  have h := LinearMap.congr_fun Sec.sum x
  rwa [LinearMap.sum_apply] at h

lemma LaxData.Sectors.trace_liftL (j : Fin (Sec.k + 1)) (X Y : Matrix (α × κ) (α × κ) ℂ) :
    trace ((liftL (Sec.P j) X)ᴴ * Y) = trace (Xᴴ * liftL (Sec.P j) Y) := by
  rw [trace_blkM, trace_blkM]
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
  rw [blkM_liftL, blkM_liftL, Sec.selfadj]

lemma LaxData.Sectors.liftL_idem (j : Fin (Sec.k + 1)) (X : Matrix (α × κ) (α × κ) ℂ) :
    liftL (Sec.P j) (liftL (Sec.P j) X) = liftL (Sec.P j) X :=
  blkM_ext fun c c' => by rw [blkM_liftL, blkM_liftL, Sec.P_idem]

/-- **Schur's lemma** for a sector: an endomorphism of `End(Aux)` commuting with the
conjugation action is a scalar on each sector. -/
theorem LaxData.Sectors.scalar (j : Fin (Sec.k + 1)) (φ : Module.End ℂ (Matrix α α ℂ))
    (hφ : ∀ b, φ ∘ₗ adM (T b) = adM (T b) ∘ₗ φ) :
    ∃ c : ℂ, Sec.P j ∘ₗ φ ∘ₗ Sec.P j = c • Sec.P j := by
  set V := LinearMap.range (Sec.P j)
  set ψ := Sec.P j ∘ₗ φ ∘ₗ Sec.P j with hψ
  have hψV : ∀ x ∈ V, ψ x ∈ V := fun x _ => LinearMap.mem_range_self _ _
  have hψadM : ∀ b x, ψ (adM (T b) x) = adM (T b) (ψ x) := by
    intro b x
    simp only [hψ, LinearMap.comp_apply]
    rw [Sec.P_adM, ← LinearMap.comp_apply φ, hφ b, LinearMap.comp_apply, Sec.P_adM]
  have : Nontrivial V := by
    obtain ⟨x, hx⟩ : ∃ x, Sec.P j x ≠ 0 := by
      by_contra h; push Not at h; exact Sec.nonzero j (LinearMap.ext h)
    exact ⟨⟨⟨Sec.P j x, LinearMap.mem_range_self _ _⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ψ.restrict hψV)
  refine ⟨c, ?_⟩
  set K : Submodule ℂ (Matrix α α ℂ) := V ⊓ LinearMap.ker (ψ - c • LinearMap.id) with hKdef
  have hmemK : ∀ Y, Y ∈ K ↔ Y ∈ V ∧ ψ Y = c • Y := by
    intro Y
    simp only [hKdef, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hinv : ∀ b, ∀ Y ∈ K, adM (T b) Y ∈ K := by
    intro b Y hY
    obtain ⟨hYV, hYc⟩ := (hmemK Y).1 hY
    refine (hmemK _).2 ⟨?_, ?_⟩
    · obtain ⟨Y', rfl⟩ := hYV
      rw [← Sec.P_adM]; exact LinearMap.mem_range_self _ _
    · rw [hψadM, hYc, map_smul]
  have hK : K = V := by
    rcases Sec.irred j K inf_le_left hinv with h | h
    · exfalso
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      have hv1 := Module.End.mem_eigenspace_iff.mp hv.1
      have hvK : (v : Matrix α α ℂ) ∈ K := (hmemK _).2 ⟨v.2, by
        have := congrArg Subtype.val hv1
        simpa [LinearMap.restrict_apply] using this⟩
      rw [h, Submodule.mem_bot] at hvK
      exact hv.2 (Subtype.ext hvK)
    · exact h
  refine LinearMap.ext fun x => ?_
  have hx : Sec.P j x ∈ K := hK ▸ LinearMap.mem_range_self _ x
  have h1 := ((hmemK _).1 hx).2
  have h2 : ψ (Sec.P j x) = ψ x := by simp only [hψ, LinearMap.comp_apply, Sec.P_idem]
  rw [h2] at h1
  simpa [hψ] using h1

end Sec

/-! ### Hilbert–Schmidt facts -/

lemma trace_self_eq_hn_sq {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    trace (Xᴴ * X) = ((hn X ^ 2 : ℝ) : ℂ) := by
  rw [← inner_hsEquiv, inner_self_eq_norm_sq_to_K]; push_cast; rfl

lemma trace_single_mul (a a' : α) (X : Matrix α α ℂ) :
    trace ((Matrix.single a a' (1 : ℂ))ᴴ * X) = X a a' := by
  rw [conjTranspose_single, star_one, Matrix.trace, Finset.sum_eq_single a']
  · simp
  · intro b _ hb; simp only [Matrix.diag_apply]
    exact single_mul_apply_of_ne (c := (1 : ℂ)) a' a b b hb X
  · simp

lemma linearMap_trace_eq_sum (φ : Module.End ℂ (Matrix α α ℂ)) :
    LinearMap.trace ℂ (Matrix α α ℂ) φ = ∑ p : α × α, φ (Matrix.single p.1 p.2 1) p.1 p.2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ α α), Matrix.trace]
  refine sum_congr rfl fun p _ => ?_
  have hrepr : ∀ X : Matrix α α ℂ, (Matrix.stdBasis ℂ α α).repr X p = X p.1 p.2 := fun X => by
    simp [Matrix.stdBasis, Module.Basis.map_repr, Pi.basis_repr, Pi.basisFun_repr]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, ← Prod.mk.eta (p := p),
    Matrix.stdBasis_eq_single]

/-! ### The one-site conjugation `𝒱` and lem:sector-chain(i) -/

section Law

variable {N : ℕ} {T : Fin N → Matrix α α ℂ}

/-- `𝒱(M) = R^*(M ⊗ 1)R`. -/
def vcj (R : Matrix (α × κ) (α × κ) ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun M := Rᴴ * (M ⊗ₖ (1 : Matrix κ κ ℂ)) * R
  map_add' M M' := by rw [add_kronecker, Matrix.mul_add, Matrix.add_mul]
  map_smul' z M := by
    simp only [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma vcj_apply (R : Matrix (α × κ) (α × κ) ℂ) (M : Matrix α α ℂ) :
    vcj R M = Rᴴ * (M ⊗ₖ (1 : Matrix κ κ ℂ)) * R := rfl

/-- `X ↦ τ_κ(R X R^*)`: the adjoint of `𝒱` up to the factor `|κ|` (`trace_vcj`). -/
def vadj (R : Matrix (α × κ) (α × κ) ℂ) : Matrix (α × κ) (α × κ) ℂ →ₗ[ℂ] Matrix α α ℂ :=
  trRL ∘ₗ (LinearMap.mulLeft ℂ R ∘ₗ LinearMap.mulRight ℂ Rᴴ)

lemma vadj_apply (R X : Matrix (α × κ) (α × κ) ℂ) : vadj R X = trR (R * X * Rᴴ) := by
  simp [vadj, trRL_apply, Matrix.mul_assoc]

lemma trace_vcj (R : Matrix (α × κ) (α × κ) ℂ) (M : Matrix α α ℂ) (X : Matrix (α × κ) (α × κ) ℂ) :
    trace ((vcj R M)ᴴ * X) = (Fintype.card κ : ℂ) * trace (Mᴴ * vadj R X) := by
  rw [vcj_apply, vadj_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, ← trace_kron_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {D : Fin N → Matrix κ κ ℂ} {R : Matrix (α × κ) (α × κ) ℂ}

lemma vcj_adM (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1)
    (hJ : ∀ b, R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * R) (b : Fin N)
    (M : Matrix α α ℂ) :
    vcj R (adM (T b) M) = adM (T b ⊗ₖ 1 + 1 ⊗ₖ D b) (vcj R M) := by
  set J := T b ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix α α ℂ) ⊗ₖ D b
  have hJb : R * J = J * R := hJ b
  have hJ' : Rᴴ * J = J * Rᴴ := by
    calc Rᴴ * J = Rᴴ * J * (R * Rᴴ) := by rw [hR', Matrix.mul_one]
      _ = Rᴴ * (R * J) * Rᴴ := by rw [hJb]; simp only [Matrix.mul_assoc]
      _ = J * Rᴴ := by rw [← Matrix.mul_assoc Rᴴ R, hR, Matrix.one_mul]
  have hk : (adM (T b) M) ⊗ₖ (1 : Matrix κ κ ℂ) = J * (M ⊗ₖ 1) - (M ⊗ₖ 1) * J := by
    simp only [J, adM_apply'', Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sub_kron]
    abel
  rw [vcj_apply, vcj_apply, hk, adM_apply'', Matrix.mul_sub, Matrix.sub_mul]
  have e1 : Rᴴ * (J * (M ⊗ₖ 1)) * R = J * (Rᴴ * (M ⊗ₖ 1) * R) := by
    rw [← Matrix.mul_assoc, hJ']; simp only [Matrix.mul_assoc]
  have e2 : Rᴴ * ((M ⊗ₖ 1) * J) * R = Rᴴ * (M ⊗ₖ 1) * R * J := by
    simp only [Matrix.mul_assoc]; rw [hJb]
  rw [e1, e2]

lemma blkM_adM_J (b : Fin N) (X : Matrix (α × κ) (α × κ) ℂ) (c c' : κ) :
    blkM (adM (T b ⊗ₖ 1 + 1 ⊗ₖ D b) X) c c'
      = adM (T b) (blkM X c c') + (∑ y, D b c y • blkM X y c' - ∑ y, D b y c' • blkM X c y) := by
  rw [adM_apply'', Matrix.add_mul, Matrix.mul_add, blkM_sub, blkM_add, blkM_add, blkM_kron_mul,
    blkM_mul_kron, blkM_onekron_mul, blkM_mul_onekron, adM_apply'']
  abel

lemma liftL_adM (Sec : LaxData.Sectors T) (l : Fin (Sec.k + 1)) (b : Fin N)
    (X : Matrix (α × κ) (α × κ) ℂ) :
    liftL (Sec.P l) (adM (T b ⊗ₖ 1 + 1 ⊗ₖ D b) X)
      = adM (T b ⊗ₖ 1 + 1 ⊗ₖ D b) (liftL (Sec.P l) X) :=
  blkM_ext fun c c' => by
    rw [blkM_liftL, blkM_adM_J, blkM_adM_J, map_add, map_sub, map_sum, map_sum, Sec.P_adM,
      blkM_liftL]
    simp only [map_smul, blkM_liftL]

lemma vadj_adM (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1)
    (hJ : ∀ b, R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * R) (b : Fin N)
    (X : Matrix (α × κ) (α × κ) ℂ) :
    vadj R (adM (T b ⊗ₖ 1 + 1 ⊗ₖ D b) X) = adM (T b) (vadj R X) := by
  set J := T b ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix α α ℂ) ⊗ₖ D b
  have hJb : R * J = J * R := hJ b
  have hJ' : J * Rᴴ = Rᴴ * J := by
    calc J * Rᴴ = (Rᴴ * R) * J * Rᴴ := by rw [hR, Matrix.one_mul]
      _ = Rᴴ * (R * J) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = Rᴴ * J := by rw [hJb, Matrix.mul_assoc, Matrix.mul_assoc, hR', Matrix.mul_one]
  rw [vadj_apply, vadj_apply, adM_apply'', adM_apply'', Matrix.mul_sub, Matrix.sub_mul]
  have e1 : R * (J * X) * Rᴴ = J * (R * X * Rᴴ) := by
    rw [← Matrix.mul_assoc, hJb]; simp only [Matrix.mul_assoc]
  have e2 : R * (X * J) * Rᴴ = R * X * Rᴴ * J := by
    simp only [Matrix.mul_assoc]; rw [hJ']
  rw [e1, e2, trR_sub]
  simp only [J, Matrix.add_mul, Matrix.mul_add, trR_add, trR_kron_mul, trR_mul_kron,
    trR_one_kron_comm]
  abel

/-- `A = 𝒱^† (Π_l ⊗ id) 𝒱`, up to the factor `|κ|`. -/
def secA (Sec : LaxData.Sectors T) (R : Matrix (α × κ) (α × κ) ℂ) (l : Fin (Sec.k + 1)) :
    Module.End ℂ (Matrix α α ℂ) :=
  vadj R ∘ₗ liftLin (Sec.P l) ∘ₗ vcj R

lemma secA_comm (Sec : LaxData.Sectors T) (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1)
    (hJ : ∀ b, R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * R) (l : Fin (Sec.k + 1))
    (b : Fin N) : secA Sec R l ∘ₗ adM (T b) = adM (T b) ∘ₗ secA Sec R l := by
  refine LinearMap.ext fun M => ?_
  simp only [secA, LinearMap.comp_apply, liftLin_apply]
  rw [vcj_adM hR hR' hJ, liftL_adM, vadj_adM hR hR' hJ]

lemma trace_secA (Sec : LaxData.Sectors T) (l : Fin (Sec.k + 1)) (M M' : Matrix α α ℂ) :
    trace ((liftL (Sec.P l) (vcj R M))ᴴ * liftL (Sec.P l) (vcj R M'))
      = (Fintype.card κ : ℂ) * trace (Mᴴ * secA Sec R l M') := by
  rw [Sec.trace_liftL, Sec.liftL_idem, trace_vcj]; rfl

/-- **lem:sector-chain(i)** for one block: for a unitary gate `R` on `Aux ⊗ ℂ^κ` commuting with
`T^b ⊗ 1 + 1 ⊗ D^b` and a sector decomposition of `End(Aux)`,
`‖(Π_l ⊗ id) R^*(M ⊗ 1)R‖² = |κ| Σ_j p_jl ‖Π_j M‖²` (unnormalized Hilbert–Schmidt norms). The
proof is the manuscript's: `𝒱^*(Π_l ⊗ id)𝒱` is equivariant, so it maps each sector to itself
as a scalar and the sectors to each other as zero (Schur). -/
theorem sector_law (Sec : LaxData.Sectors T) [Nonempty κ] (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1)
    (hJ : ∀ b, R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * R) (l : Fin (Sec.k + 1))
    (M : Matrix α α ℂ) :
    hn (liftL (Sec.P l) (vcj R M)) ^ 2
      = Fintype.card κ * ∑ i, LaxData.pjl R (Sec.P i) (Sec.P l) * hn (Sec.P i M) ^ 2 := by
  have hA := secA_comm Sec hR hR' hJ l
  choose c hc using fun i => Sec.scalar i (secA Sec R l) hA
  have hd : ∀ i x, secA Sec R l (Sec.P i x) = c i • Sec.P i x := by
    intro i x
    rw [← Sec.sum_apply (secA Sec R l (Sec.P i x)), Finset.sum_eq_single i]
    · exact LinearMap.congr_fun (hc i) x
    · intro i' _ hi'
      exact LinearMap.congr_fun (Sec.inequiv i i' (Ne.symm hi') (secA Sec R l) hA) x
    · simp
  have hQ : ∀ M : Matrix α α ℂ,
      trace (Mᴴ * secA Sec R l M) = ∑ i, c i * ((hn (Sec.P i M) ^ 2 : ℝ) : ℂ) := by
    intro M
    have e : secA Sec R l M = ∑ i, secA Sec R l (Sec.P i M) := by
      rw [← map_sum, Sec.sum_apply]
    rw [e, Matrix.mul_sum, Matrix.trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Sec.P_idem i M, ← Sec.selfadj,
      Sec.P_idem, trace_self_eq_hn_sq]
  have hpjl : ∀ i, LaxData.pjl R (Sec.P i) (Sec.P l) = (c i).re := by
    intro i
    have hfr : (Module.finrank ℂ (LinearMap.range (Sec.P i)) : ℝ) ≠ 0 := by
      have hne : LinearMap.range (Sec.P i) ≠ ⊥ := by
        rw [Ne, LinearMap.range_eq_bot]; exact Sec.nonzero i
      exact_mod_cast (Submodule.finrank_eq_zero (S := LinearMap.range (Sec.P i))).not.mpr hne
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hproj : LinearMap.IsProj (LinearMap.range (Sec.P i)) (Sec.P i) :=
      ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, Sec.P_idem]⟩
    have htr := hproj.trace
    rw [linearMap_trace_eq_sum] at htr
    have hterm : ∀ a a' : α, (trace ((liftL (Sec.P l) (Rᴴ * (Sec.P i (Matrix.single a a' 1) ⊗ₖ 1)
        * R))ᴴ * liftL (Sec.P l) (Rᴴ * (Sec.P i (Matrix.single a a' 1) ⊗ₖ 1) * R))).re
        = (Fintype.card κ : ℝ) * ((c i) * Sec.P i (Matrix.single a a' 1) a a').re := by
      intro a a'
      have := trace_secA (R := R) Sec l (Sec.P i (Matrix.single a a' 1))
        (Sec.P i (Matrix.single a a' 1))
      rw [vcj_apply] at this
      rw [this, hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Sec.selfadj, Sec.P_idem,
        trace_single_mul]
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    unfold LaxData.pjl
    simp_rw [hterm, ← Finset.mul_sum]
    have hs : ∑ a, ∑ a', ((c i) * Sec.P i (Matrix.single a a' 1) a a').re
        = ((c i) * (Module.finrank ℂ (LinearMap.range (Sec.P i)) : ℂ)).re := by
      rw [← htr, Finset.mul_sum, Complex.re_sum, Fintype.sum_prod_type]
    rw [hs, mul_comm (c i), ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    field_simp
  have h1 : ((hn (liftL (Sec.P l) (vcj R M)) ^ 2 : ℝ) : ℂ)
      = (Fintype.card κ : ℂ) * ∑ i, c i * ((hn (Sec.P i M) ^ 2 : ℝ) : ℂ) := by
    rw [← trace_self_eq_hn_sq, trace_secA, hQ]
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at h2
  rw [h2]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hpjl, mul_comm (c i), Complex.re_ofReal_mul, mul_comm]

end Law

/-! ### The sector chain is an absorbing stochastic matrix -/

section Rows

variable {N : ℕ} {T : Fin N → Matrix α α ℂ} (Sec : LaxData.Sectors T)

lemma LaxData.Sectors.isProj (j : Fin (Sec.k + 1)) :
    LinearMap.IsProj (LinearMap.range (Sec.P j)) (Sec.P j) :=
  ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, Sec.P_idem]⟩

lemma LaxData.Sectors.finrank_ne_zero (j : Fin (Sec.k + 1)) :
    (Module.finrank ℂ (LinearMap.range (Sec.P j)) : ℝ) ≠ 0 := by
  have hne : LinearMap.range (Sec.P j) ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot]; exact Sec.nonzero j
  exact_mod_cast (Submodule.finrank_eq_zero (S := LinearMap.range (Sec.P j))).not.mpr hne

lemma LaxData.Sectors.P_zero_one : Sec.P 0 1 = 1 := by
  have h1 : (1 : Matrix α α ℂ) ∈ LinearMap.range (Sec.P 0) := by
    rw [Sec.range_zero]; exact Submodule.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := h1
  rw [← hy, Sec.P_idem]

lemma LaxData.Sectors.P_one {l : Fin (Sec.k + 1)} (hl : l ≠ 0) : Sec.P l 1 = 0 := by
  rw [← Sec.P_zero_one, Sec.P_orth hl]

/-- `Π_0 x = τ(x) 1`, `τ` the normalized trace. -/
lemma LaxData.Sectors.P_zero_apply [Nonempty α] (x : Matrix α α ℂ) :
    Sec.P 0 x = ((Fintype.card α : ℂ)⁻¹ * trace x) • 1 := by
  have h1 : Sec.P 0 x ∈ Submodule.span ℂ {(1 : Matrix α α ℂ)} := by
    rw [← Sec.range_zero]; exact LinearMap.mem_range_self _ _
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h1
  have htr : trace (Sec.P 0 x) = trace x := by
    have h := Sec.selfadj 0 1 x
    rw [Sec.P_zero_one, conjTranspose_one, Matrix.one_mul, Matrix.one_mul] at h
    exact h.symm
  rw [← hz] at htr ⊢
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← htr, mul_comm z, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-- `(Π_0 ⊗ id) Z = 1 ⊗ τ_A(Z)`. -/
lemma LaxData.Sectors.liftL_zero [Nonempty α] (Z : Matrix (α × κ) (α × κ) ℂ) :
    liftL (Sec.P 0) Z = siteHom α κ (ptrA Z) := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [liftL_apply, Sec.P_zero_apply, siteHom_apply, kronecker_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [ptrA, blkM, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma pjl_nonneg (R : Matrix (α × κ) (α × κ) ℂ) (Pj Pl : Module.End ℂ (Matrix α α ℂ)) :
    0 ≤ LaxData.pjl R Pj Pl := by
  unfold LaxData.pjl
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_)
  rw [← hn_sq]; positivity

/-- The rows of the sector chain of a unitary gate sum to one (lem:sector-chain(ii)). -/
lemma pjl_row_one [Nonempty κ] (R : Matrix (α × κ) (α × κ) ℂ) (hR : R * Rᴴ = 1)
    (j : Fin (Sec.k + 1)) : ∑ l, LaxData.pjl R (Sec.P j) (Sec.P l) = 1 := by
  rw [pjl_row_sum Sec R hR j]
  have htr := (Sec.isProj j).trace
  rw [linearMap_trace_eq_sum, Fintype.sum_prod_type] at htr
  have hterm : ∀ a a' : α, (trace ((Sec.P j (Matrix.single a a' 1))ᴴ
      * Sec.P j (Matrix.single a a' 1))).re = (Sec.P j (Matrix.single a a' 1) a a').re := by
    intro a a'
    rw [Sec.selfadj, Sec.P_idem, trace_single_mul]
  simp_rw [hterm]
  simp only [← Complex.re_sum]
  simp only at htr
  rw [htr, Complex.natCast_re, inv_mul_cancel₀ (Sec.finrank_ne_zero j)]

/-- `0` is absorbing: `p_{0l} = 0` for `l ≠ 0` (lem:sector-chain(ii)). -/
lemma pjl_zero_left [Nonempty α] (R : Matrix (α × κ) (α × κ) ℂ) (hR : Rᴴ * R = 1)
    {l : Fin (Sec.k + 1)} (hl : l ≠ 0) : LaxData.pjl R (Sec.P 0) (Sec.P l) = 0 := by
  have h : ∀ x : Matrix α α ℂ, liftL (Sec.P l) (Rᴴ * (Sec.P 0 x ⊗ₖ 1) * R) = 0 := by
    intro x
    rw [Sec.P_zero_apply, smul_kronecker, one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hR, ← one_kronecker_one, ← liftLin_apply, map_smul, liftLin_apply,
      liftL_kron, Sec.P_one hl, zero_kronecker, smul_zero]
  unfold LaxData.pjl
  simp [h]

end Rows

/-! ### The law at a fresh site of a row of gates -/

section Site

open Kpz.Rows

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

lemma thF_mul_apply (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ)
    (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) (a a' : α) (c c' : Cfg d r) :
    (thF j X * M) (a, c) (a', c')
      = ∑ b, ∑ z, X (a, c j) (b, z) * M (b, Function.update c j z) (a', c') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_update c j (fun e z => X (a, c j) (b, z) * M (b, e) (a', c'))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [thF]
  split_ifs <;> simp

lemma mul_thF_apply (j : Fin r) (M : Matrix (α × Cfg d r) (α × Cfg d r) ℂ)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) (a a' : α) (c c' : Cfg d r) :
    (M * thF j X) (a, c) (a', c')
      = ∑ b, ∑ z, M (a, c) (b, Function.update c' j z) * X (b, z) (a', c' j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_update c' j (fun e z => M (a, c) (b, e) * X (b, z) (a', c' j))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [thF]
  by_cases h : c' = Function.update e j (c' j)
  · rw [if_pos h, if_pos ((update_eq_iff c' e j).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((update_eq_iff c' e j).1 h'))]; simp

/-- Entries of an operator acting trivially on site `j`. -/
lemma SU_comm_entry {j : Fin r} {Y : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hY : (SU α j).Comm Y) (x y : Fin d) (a a' : α) (c c' : Cfg d r) :
    (if y = c' j then Y (a, c) (a', Function.update c' j x) else 0)
      = if x = c j then Y (a, Function.update c j y) (a', c') else 0 := by
  have h := congrFun (congrFun (hY x y) (a, c)) (a', c')
  rw [SU_E, siteHom_apply, mul_onekron_apply, onekron_mul_apply] at h
  have h1 := mul_loc_apply j (eu x y) (Matrix.of fun e e' => Y (a, e) (a', e')) c c'
  have h2 := loc_mul_apply j (eu x y) (Matrix.of fun e e' => Y (a, e) (a', e')) c c'
  rw [Matrix.mul_apply] at h1 h2
  simp only [Matrix.of_apply] at h1 h2
  rw [h1, h2] at h
  simp only [eu_apply] at h
  convert h using 1
  · rw [Finset.sum_eq_single x]
    · by_cases hy : y = c' j <;> simp [hy]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [Finset.sum_eq_single y]
    · by_cases hx : x = c j
      · subst hx; simp
      · simp [Ne.symm hx]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- An operator acting trivially on site `j` is diagonal there, with entries independent of
the site-`j` letter. -/
lemma SU_comm_apply {j : Fin r} {Y : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hY : (SU α j).Comm Y) (x0 : Fin d) (a a' : α) (c c' : Cfg d r) :
    Y (a, c) (a', c') = if c j = c' j then
      Y (a, Function.update c j x0) (a', Function.update c' j x0) else 0 := by
  split_ifs with h
  · have e := SU_comm_entry hY (c j) x0 a a' c (Function.update c' j x0)
    simp only [Function.update_self, Function.update_idem, if_true] at e
    rw [← e, h, Function.update_eq_self]
  · have e := SU_comm_entry hY (c' j) (c' j) a a' c c'
    simp only [Function.update_eq_self, if_true] at e
    rw [e, if_neg (Ne.symm h)]

/-- Splitting a configuration into its letter at `j` and the rest. -/
lemma sum_cfg_split {M : Type*} [AddCommMonoid M] (j : Fin r) (x0 : Fin d)
    (g : Cfg d r → Fin d → M) :
    ∑ c : Cfg d r, g (Function.update c j x0) (c j)
      = ∑ σ ∈ Finset.univ.filter (fun σ : Cfg d r => σ j = x0), ∑ x, g σ x := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun c => (Function.update c j x0, c j))
    (fun p => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro c _; simp
  · intro p _; simp
  · intro c _; simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    rw [← hp, Function.update_eq_self]
  · intro c _; rfl

variable [NeZero d] {N : ℕ} {T : Fin N → Matrix α α ℂ} {D : Fin N → Matrix (Fin d) (Fin d) ℂ}

/-- The block of `R_j^* Y R_j` at `(c, c')`, for `Y` acting trivially on site `j`. -/
lemma blkM_conj_Rg (G : Gate α d) {j : Fin r} {Y : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hY : (SU α j).Comm Y) (x0 : Fin d) (c c' : Cfg d r) :
    blkM ((G.Rg j)ᴴ * Y * G.Rg j) c c'
      = blkM (vcj G.R (blkM Y (Function.update c j x0) (Function.update c' j x0))) (c j) (c' j) := by
  ext a a'
  have hRs : (G.Rg j)ᴴ = thF j G.Rᴴ := by
    unfold Gate.Rg; rw [← thA_conjTranspose]; rfl
  simp only [blkM, Matrix.of_apply]
  rw [Matrix.mul_assoc, hRs, thF_mul_apply, vcj_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [Gate.Rg, thA_apply, mul_thF_apply, kron1_mul_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single z]
  · rw [SU_comm_apply hY x0, if_pos (by simp), Function.update_idem, Function.update_idem]; rfl
  · intro z' _ hz'
    rw [SU_comm_apply hY x0, if_neg (by simpa using Ne.symm hz'), zero_mul]
  · simp

/-- **lem:sector-chain(i) at a fresh site**: if `Y` acts trivially on site `j`, the sector
weights of `R_j^* Y R_j` are `Σ_i p_il ‖(Π_i ⊗ id) Y‖²`. -/
theorem sector_law_site (Sec : LaxData.Sectors T) (G : Gate α d)
    (hJ : ∀ b, G.R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * G.R) {j : Fin r}
    {Y : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} (hY : (SU α j).Comm Y) (l : Fin (Sec.k + 1)) :
    hn (liftL (Sec.P l) ((G.Rg j)ᴴ * Y * G.Rg j)) ^ 2
      = ∑ i, LaxData.pjl G.R (Sec.P i) (Sec.P l) * hn (liftL (Sec.P i) Y) ^ 2 := by
  set x0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  set Sf := Finset.univ.filter (fun σ : Cfg d r => σ j = x0)
  set Yb := fun σ σ' => blkM Y σ σ'
  have hsplit : ∀ F : Cfg d r → Fin d → Cfg d r → Fin d → ℝ,
      ∑ c, ∑ c', F (Function.update c j x0) (c j) (Function.update c' j x0) (c' j)
        = ∑ σ ∈ Sf, ∑ σ' ∈ Sf, ∑ x, ∑ x', F σ x σ' x' := by
    intro F
    rw [sum_cfg_split j x0 (fun σ x => ∑ c', F σ x (Function.update c' j x0) (c' j))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 : ∀ x, ∑ c', F σ x (Function.update c' j x0) (c' j) = ∑ σ' ∈ Sf, ∑ x', F σ x σ' x' :=
      fun x => sum_cfg_split j x0 (fun σ' x' => F σ x σ' x')
    simp_rw [h2]
    exact Finset.sum_comm
  -- the left side
  have hL : hn (liftL (Sec.P l) ((G.Rg j)ᴴ * Y * G.Rg j)) ^ 2
      = ∑ σ ∈ Sf, ∑ σ' ∈ Sf, hn (liftL (Sec.P l) (vcj G.R (Yb σ σ'))) ^ 2 := by
    rw [hn_sq_blkM]
    simp_rw [blkM_liftL, blkM_conj_Rg G hY x0]
    rw [hsplit (fun σ x σ' x' => hn (Sec.P l (blkM (vcj G.R (Yb σ σ')) x x')) ^ 2)]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
    rw [hn_sq_blkM]
    simp_rw [blkM_liftL]
  -- the right side
  have hR : ∀ i, hn (liftL (Sec.P i) Y) ^ 2
      = ∑ σ ∈ Sf, ∑ σ' ∈ Sf, (d : ℝ) * hn (Sec.P i (Yb σ σ')) ^ 2 := by
    intro i
    rw [hn_sq_blkM]
    have hb : ∀ c c', blkM Y c c' = if c j = c' j then
        Yb (Function.update c j x0) (Function.update c' j x0) else 0 := by
      intro c c'
      ext a a'
      simp only [Yb, blkM, Matrix.of_apply]
      rw [SU_comm_apply hY x0]
      split_ifs <;> simp
    simp_rw [blkM_liftL, hb]
    rw [hsplit (fun σ x σ' x' => hn (Sec.P i (if x = x' then Yb σ σ' else 0)) ^ 2)]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
    have : ∀ x : Fin d, ∑ x', hn (Sec.P i (if x = x' then Yb σ σ' else 0)) ^ 2
        = hn (Sec.P i (Yb σ σ')) ^ 2 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; rw [if_neg (Ne.symm hx'), map_zero]; simp [hn]
      · simp
    simp_rw [this]
    simp
  rw [hL]
  simp_rw [hR, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [sector_law Sec G.unit_left G.unit_right hJ l, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Site

/-! ### Absorption from a supersolution (prop:absorption) -/

section Absorb

open Kpz.Rows Kpz.Rows.Finite

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]
  {N : ℕ} {T : Fin N → Matrix α α ℂ} {D : Fin N → Matrix (Fin d) (Fin d) ℂ}

/-- The squared norm of the auxiliary-traceless part is the mass outside the sector `0`. -/
lemma hn_sq_sub_ptrA (Sec : LaxData.Sectors T) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Matrix (α × κ) (α × κ) ℂ) :
    hn (Z - siteHom α κ (ptrA Z)) ^ 2
      = ∑ i, hn (liftL (Sec.P i) Z) ^ 2 - hn (liftL (Sec.P 0) Z) ^ 2 := by
  have h1 : ∑ i, hn (liftL (Sec.P i) Z) ^ 2 = hn Z ^ 2 := by
    simp_rw [hn_sq]; exact sec_pyth_liftL Sec Z
  rw [h1, Sec.liftL_zero, hn_sq_pyth Z]
  ring

/-- **prop:absorption from a supersolution of the sector chain**: if the gate `R` commutes with
`T^b ⊗ 1 + 1 ⊗ D^b` and the first-step inequalities `m_j ≥ 1 + Σ_l p_jl m_l` (`j ≠ 0`, `m_0 = 0`)
have a solution `0 ≤ m ≤ M`, then `G` absorbs with `C = √2`, `c = (log 2)/2`, `L = 2M + 1`
(the proof of prop:absorption: the sector weights evolve by the chain, lem:sector-chain(i), and the
mass outside `0` halves every `2M + 1` steps, `Kpz.Rows.Finite.Chain.chain_decay`). -/
theorem absorbs_of_supersolution (Sec : LaxData.Sectors T) (G : Gate α d)
    (hJ : ∀ b, G.R * (T b ⊗ₖ 1 + 1 ⊗ₖ D b) = (T b ⊗ₖ 1 + 1 ⊗ₖ D b) * G.R)
    (m : Fin (Sec.k + 1) → ℝ) (hm0 : m 0 = 0) (hm : ∀ j, 0 ≤ m j)
    (hsup : ∀ j, j ≠ 0 → 1 + ∑ l, LaxData.pjl G.R (Sec.P j) (Sec.P l) * m l ≤ m j)
    {M : ℝ} (hM : ∀ j, m j ≤ M) :
    G.Absorbs (Real.sqrt 2) (Real.log 2 / 2) (2 * M + 1) := by
  intro n l hl Y hY
  set ext : (Fin (Sec.k + 1) → ℝ) → ℕ → ℝ := fun f i => if h : i < Sec.k + 1 then f ⟨i, h⟩ else 0
    with hext
  set p' : ℕ → ℕ → ℝ := fun i i' => if h : i < Sec.k + 1 ∧ i' < Sec.k + 1 then
    LaxData.pjl G.R (Sec.P ⟨i, h.1⟩) (Sec.P ⟨i', h.2⟩) else 0 with hp'
  have hsum : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (Sec.k + 1), f i = ∑ i : Fin (Sec.k + 1), f i :=
    fun f => (Fin.sum_univ_eq_sum_range f (Sec.k + 1)).symm
  let Ch : Kpz.Rows.Finite.Chain Sec.k :=
    { p := p'
      nonneg := fun i i' => by
        simp only [hp']; split_ifs
        · exact pjl_nonneg _ _ _
        · exact le_rfl
      row := fun i hi => by
        rw [hsum]
        have e : ∀ i' : Fin (Sec.k + 1), p' i i' = LaxData.pjl G.R (Sec.P ⟨i, by omega⟩) (Sec.P i') :=
          fun i' => by simp only [hp']; rw [dif_pos ⟨by omega, i'.isLt⟩]
        simp_rw [e]
        exact pjl_row_one Sec G.R G.unit_right _
      absorb := fun i hi => by
        simp only [hp']
        split_ifs with h
        · exact pjl_zero_left Sec G.R G.unit_left (fun e => by
            have := congrArg Fin.val e; simp at this; omega)
        · rfl }
  set Zs : ℕ → Matrix (α × Cfg d n) (α × Cfg d n) ℂ :=
    fun b => (G.Ul (l.take b))ᴴ * Y * G.Ul (l.take b) with hZs
  set w : ℕ → Fin (Sec.k + 1) → ℝ := fun b i => hn (liftL (Sec.P i) (Zs b)) ^ 2 with hw
  -- one step of the law at the fresh site `l[b]`
  have hstep : ∀ b (hb : b < l.length) (i : Fin (Sec.k + 1)),
      w (b + 1) i = ∑ i', LaxData.pjl G.R (Sec.P i') (Sec.P i) * w b i' := by
    intro b hb i
    have hZ : Zs (b + 1) = (G.Rg l[b])ᴴ * Zs b * G.Rg l[b] := by
      simp only [hZs]
      rw [List.take_succ, List.getElem?_eq_getElem hb, Option.toList_some, Gate.Ul_append,
        show G.Ul [l[b]] = G.Rg l[b] by simp [Gate.Ul], conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hfresh : (SU α l[b]).Comm (Zs b) := by
      have hl' := hl
      rw [← List.take_append_drop b l, List.nodup_append] at hl'
      have hmem : l[b] ∈ l.drop b := by
        rw [List.drop_eq_getElem_cons hb]; exact List.mem_cons_self
      obtain ⟨c1, c2⟩ := G.comm_Ul_of_ne (l.take b) fun i hi => hl'.2.2 i hi _ hmem
      exact (SU α l[b]).comm_mul ((SU α l[b]).comm_mul c2 (hY _ (List.getElem_mem hb))) c1
    simp only [hw]
    rw [hZ, sector_law_site Sec G hJ hfresh i]
  -- the evolved weights are the sector weights
  have hev : ∀ b, b ≤ l.length → ∀ i, i ≤ Sec.k → Ch.evolve (ext (w 0)) b i = ext (w b) i := by
    intro b
    induction b with
    | zero => intro _ _ _; rfl
    | succ b ih =>
      intro hb i hi
      show ∑ j ∈ Finset.range (Sec.k + 1), Ch.evolve (ext (w 0)) b j * p' j i = _
      rw [Finset.sum_congr rfl fun j hj => by
        rw [ih (by omega) j (by simpa [Nat.lt_succ_iff] using hj)], hsum]
      simp only [hext, hp']
      rw [dif_pos (by omega), hstep b (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.isLt, dif_pos ⟨j.isLt, by omega⟩, mul_comm]
  have hmass : ∀ b, b ≤ l.length →
      Chain.mass (Ch.evolve (ext (w 0)) b) Sec.k = hn (Zs b - siteHom α (Cfg d n) (ptrA (Zs b))) ^ 2 := by
    intro b hb
    have e1 : Chain.mass (Ch.evolve (ext (w 0)) b) Sec.k = Chain.mass (ext (w b)) Sec.k := by
      unfold Chain.mass
      exact Finset.sum_congr rfl fun i hi => hev b hb i (Finset.mem_Icc.1 hi).2
    have e3 : ∑ i ∈ Finset.range (Sec.k + 1), ext (w b) i = ∑ i, w b i := by
      rw [hsum]; exact Finset.sum_congr rfl fun i _ => by simp only [hext]; rw [dif_pos i.isLt]
    have e4 : ext (w b) 0 = w b 0 := by simp only [hext]; rw [dif_pos (by omega)]; rfl
    have e2 := Kpz.Rows.Finite.Chain.sum_range_split (ext (w b)) Sec.k
    rw [e3, e4] at e2
    rw [e1, hn_sq_sub_ptrA Sec]
    show ∑ i ∈ Finset.Icc 1 Sec.k, ext (w b) i = ∑ i, w b i - w b 0
    linarith
  -- the decay of the chain
  have hdec := Ch.decay_evolve (ext m) (by simp [hext, hm0])
    (fun i hi1 hiK => by
      have hi : i < Sec.k + 1 := by omega
      have h := hsup ⟨i, hi⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
      show 1 + ∑ l ∈ Finset.range (Sec.k + 1), p' i l * ext m l ≤ ext m i
      rw [hsum]
      simp only [hext, hp']
      rw [dif_pos hi]
      refine le_of_eq_of_le ?_ h
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos (show i < Sec.k + 1 ∧ (j : ℕ) < Sec.k + 1 from ⟨hi, j.isLt⟩),
        dif_pos (show (j : ℕ) < Sec.k + 1 from j.isLt)])
    (M := M) (fun i hi => by
      simp only [hext]
      rw [dif_pos (by omega)]
      exact ⟨hm _, hM _⟩)
    (π₀ := ext (w 0)) (fun i => by
      simp only [hext]; split_ifs
      · exact sq_nonneg _
      · exact le_rfl) l.length
  have h0 : Chain.mass (ext (w 0)) Sec.k = hn (Zs 0 - siteHom α (Cfg d n) (ptrA (Zs 0))) ^ 2 :=
    hmass 0 (Nat.zero_le _)
  rw [hmass _ le_rfl, h0] at hdec
  have hZL : Zs l.length = (G.Ul l)ᴴ * Y * G.Ul l := by simp [hZs]
  have hZ0 : Zs 0 = Y := by simp [hZs, Gate.Ul_nil]
  rw [hZL, hZ0] at hdec
  have hY0 : hn (Y - siteHom α (Cfg d n) (ptrA Y)) ^ 2 ≤ hn Y ^ 2 := by
    have := hn_sq_pyth Y; nlinarith [sq_nonneg (hn (siteHom α (Cfg d n) (ptrA Y)))]
  have hkey : hn ((G.Ul l)ᴴ * Y * G.Ul l - siteHom α (Cfg d n) (ptrA ((G.Ul l)ᴴ * Y * G.Ul l))) ^ 2
      ≤ (Real.sqrt 2 * Real.exp (-(Real.log 2 / 2 * l.length / (2 * M + 1))) * hn Y) ^ 2 := by
    have e : (Real.sqrt 2 * Real.exp (-(Real.log 2 / 2 * l.length / (2 * M + 1))) * hn Y) ^ 2
        = 2 * Real.exp (-(Real.log 2) * l.length / (2 * M + 1)) * hn Y ^ 2 := by
      have harg : ((2 : ℕ) : ℝ) * -(Real.log 2 / 2 * l.length / (2 * M + 1))
          = -(Real.log 2) * l.length / (2 * M + 1) := by push_cast; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul, harg]
    rw [e]
    refine hdec.trans ?_
    exact mul_le_mul_of_nonneg_left hY0 (by positivity)
  exact (pow_le_pow_iff_left₀ (hn_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (hn_nonneg _))
    two_ne_zero).1 hkey

end Absorb

/-! ### Lax families: prop:absorption from (R5) -/

section Lax

open Kpz.Rows

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- The zero-rapidity gate of a Lax family commutes with `T^b ⊗ 1 + 1 ⊗ D^b` (it is a function of
the Casimir-type operator `X = Σ_b T^b ⊗ D^b`). -/
lemma lax_R_equivariant (F : LaxData S ι) (s : ℕ) (b : Fin N) :
    F.R s 0 * ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b)
      = ((F.aux s).T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) * F.R s 0 :=
  Rof_comm_of (F.aux s) _ _ _ _ _ (Xof_comm_E (F.aux s) b)

/-- `R_s(0)^* = -R_s(0)`. -/
lemma lax_R_star (F : LaxData S ι) (hF1 : F.R1) {s : ℕ} (hs : 1 ≤ s) :
    (laxGate F hF1 s hs 0).Rᴴ = -(laxGate F hF1 s hs 0).R := by
  rw [laxGate_R, laxR_eq, Rof_conjTranspose]
  unfold Rof
  simp

/-- The zero-rapidity gates `R_t(0)`, `t ≥ 1`, of a Lax family as a family of gates (at `t = 0`
the gate is `R_1(0)`; no statement uses it). -/
def laxFam [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) : GateFam n where
  α t := ι (max t 1)
  ne t := nonempty_aux F hF4 (le_max_right t 1)
  G t := laxGate F hF1 (max t 1) (le_max_right t 1) 0

lemma laxFam_G [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) (t : ℕ) :
    (laxFam F hF1 hF4).G t = laxGate F hF1 (max t 1) (le_max_right t 1) 0 := rfl

/-- Transport of anything built from a zero-rapidity gate along `s = s'`. -/
lemma laxGate_transport {β : Sort*}
    (f : ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α], Gate α n → β)
    (F : LaxData S ι) (hF1 : F.R1) {s s' : ℕ} (h : s = s') (hs : 1 ≤ s) (hs' : 1 ≤ s')
    [Nonempty (ι s)] [Nonempty (ι s')] :
    f (ι s) (laxGate F hF1 s hs 0) = f (ι s') (laxGate F hF1 s' hs' 0) := by
  subst h; rfl

/-- For `t ≥ 1` the gate `t` of `laxFam` is `R_t(0)`. -/
lemma laxFam_transport [NeZero n] {β : Sort*}
    (f : ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α], Gate α n → β)
    (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) {t : ℕ} (ht : 1 ≤ t) :
    haveI := nonempty_aux F hF4 ht
    f _ ((laxFam F hF1 hF4).G t) = f (ι t) (laxGate F hF1 t ht 0) := by
  haveI := nonempty_aux F hF4 ht
  haveI := nonempty_aux F hF4 (le_max_right t 1)
  exact laxGate_transport f F hF1 (max_eq_left ht) (le_max_right t 1) ht

lemma laxFam_skew [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) :
    (laxFam F hF1 hF4).Skew := fun t _ => lax_R_star F hF1 (le_max_right t 1)

/-- **prop:absorption for a Lax family**: from (R5) there are `C, c > 0` such that every
zero-rapidity gate `R_t(0)`, `t ≥ 1`, satisfies `Absorbs C c L_t`, `L_t = (t+1)² log(2+t)`
(`C = √2`, `c = log 2/(2(2 C_abs + 1))`; proof of thm:lax-family, the paragraph on sec:rows). -/
theorem lax_absorbs [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) (hF5 : F.R5) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (laxFam F hF1 hF4).Absorbs C c := by
  obtain ⟨Cdeg, Cabs, h5⟩ := hF5
  have hCabs : 0 ≤ Cabs := by
    obtain ⟨Sec, -, m, hm0, -, -, hmle⟩ := h5 1 le_rfl
    have h := hmle 0
    rw [hm0, mul_assoc] at h
    have hX : (0 : ℝ) < (((1 : ℕ) : ℝ) + 1) ^ 2 * Real.log (2 + ((1 : ℕ) : ℝ)) := by
      have := Real.log_pos (show (1 : ℝ) < 2 + ((1 : ℕ) : ℝ) by norm_num); positivity
    exact (mul_nonneg_iff_of_pos_right hX).1 h
  refine ⟨Real.sqrt 2, Real.log 2 / (2 * (2 * Cabs + 1)), Real.sqrt_pos.2 (by norm_num),
    div_pos (Real.log_pos (by norm_num)) (by positivity), fun t ht => ?_⟩
  have hs : 1 ≤ max t 1 := le_max_right t 1
  have hst : Lsec (max t 1) = Lsec t := by rw [max_eq_left ht]
  obtain ⟨Sec, -, m, hm0, hmnn, hsup, hmle⟩ := h5 (max t 1) hs
  haveI := nonempty_aux F hF4 hs
  have hA := absorbs_of_supersolution Sec ((laxFam F hF1 hF4).G t)
    (lax_R_equivariant F (max t 1)) m hm0 hmnn hsup (M := Cabs * Lsec t) fun j => by
      refine (hmle j).trans (le_of_eq ?_); rw [← hst]; unfold Lsec; ring
  refine hA.mono (Real.sqrt_nonneg _) fun b => ?_
  have hL1 : 1 ≤ Lsec t := Kpz.Rows.one_le_Lsec ht
  have hpos : 0 < 2 * (Cabs * Lsec t) + 1 := by positivity
  have hle : 2 * (Cabs * Lsec t) + 1 ≤ (2 * Cabs + 1) * Lsec t := by nlinarith
  have hb : (0 : ℝ) ≤ Real.log 2 / 2 * b := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  calc Real.log 2 / (2 * (2 * Cabs + 1)) * b / Lsec t
      = Real.log 2 / 2 * b / ((2 * Cabs + 1) * Lsec t) := by
        field_simp
    _ ≤ Real.log 2 / 2 * b / (2 * (Cabs * Lsec t) + 1) :=
        div_le_div_of_nonneg_left hb hpos hle

/-- For a Lax family the zero-rapidity rows and their adjoints are fibred at every `k`, with the
fibre form of cor:localize-step (`Kpz.Rows.Gate.fibOp_Trow_step`), and **cor:row-unitary**:
`T_t` is unitary on `ℋ` and `T_t(k)` is unitary for every `k`. -/
theorem lax_rows [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) (hF5 : F.R5) {t : ℕ}
    (ht : 1 ≤ t) :
    (∀ k, Kpz.Fibre.Fibred k ((laxFam F hF1 hF4).G t).Trow ∧
      Kpz.Fibre.Fibred k ((laxFam F hF1 hF4).G t).TrowA) ∧
    ((laxFam F hF1 hF4).G t).Trow ∈ unitary (Kpz.Setting.Hs n →L[ℂ] Kpz.Setting.Hs n) ∧
    ∀ k, ((laxFam F hF1 hF4).G t).Tf k ∈ unitary (Kpz.Fibre.Kf n →L[ℂ] Kpz.Fibre.Kf n) := by
  obtain ⟨C, c, hC, hc, hA⟩ := lax_absorbs F hF1 hF4 hF5
  have hR := laxFam_skew F hF1 hF4 t ht
  set G := (laxFam F hF1 hF4).G t
  exact ⟨fun k => ⟨G.fibred_Trow (hA t ht) hC.le hc (Lsec_pos t) k,
      G.fibred_TrowA (hA t ht) hR hC.le hc (Lsec_pos t) k⟩,
    G.Trow_unitary (hA t ht) hR hc (Lsec_pos t),
    fun k => G.Tf_unitary (hA t ht) hR hC.le hc (Lsec_pos t) k⟩

end Lax

end Kpz.LaxFamily
