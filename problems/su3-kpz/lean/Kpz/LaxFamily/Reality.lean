import Kpz.Rows.Symmetry
import Kpz.Rows.Localize
import Kpz.Singlet.Evolve
import Kpz.LaxFamily.Assemble
import Kpz.LaxFamily.ChargeConj

/-!
# lem:reality and prop:localize-products for a Lax family

For a two-eigenvalue Lax family `F` with charge `q = π_V(y)` (def:lax-family), (R6) gives a unitary
`u` of `V` in whose basis the bond `h` is real and the torus elements `H_k` act diagonally with
pairwise distinct joint eigenvalues, `y ∈ span_ℝ H`, and unitaries `V_s` with
`(V_s ⊗ θ) \bar Z_s (V_s ⊗ θ)^* = Z_s`, `θ = u^* \bar u`.  The set `ℛ` of lem:reality is
`SymSet` (`Kpz/Rows/Symmetry.lean`) for the antiunitary `κ(Y) = θ^{⊗ℤ} \bar Y θ^{*⊗ℤ}` and the
torus `g_{k,τ} = e^{iτ π_V(H_k)}` (`laxTorus`):

* `lax_gate_kap`, `lax_gate_torus`: the gates `R_s(0)` satisfy `(V_s ⊗ θ)^* R (V_s ⊗ θ) = -\bar R`
  and `(ρ ⊗ g)^* R (ρ ⊗ g) = R` for `ρ = e^{iτ π_s(H_k)}`, `g = e^{iτ π_V(H_k)}` (`expI_kron`:
  `R_s(0)` commutes with `π_s(H_k) ⊗ 1 + 1 ⊗ π_V(H_k)`);
* `lax_xv_mem`: `𝗑 ∈ ℛ` (`h` and `q` are real in the basis `u` and torus invariant);
* `lax_oneSite`: a one-site matrix with the three symmetries vanishes (in the basis `u` the torus
  makes it diagonal, Hermiticity makes the diagonal real and `κ` makes it imaginary);
* `lax_reality`: **lem:reality** for every Lax family: `𝗑 ∈ ℛ`, `ℛ` is stable under `E_Λ T_t`,
  `E_Λ T_t^*` and averages (`RowStable`), and its elements lie in `ℋ_0` with no one-site part;
* `lax_localize`: **prop:localize-products** for every Lax family in the fibre at every `k`, with
  `O ∈ ℋ_0` without one-site part (prop:absorption from (R5), `lax_absorbs`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax
open scoped Kronecker Matrix.Norms.Frobenius

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Setting Kpz.Rows Kpz.Singlet Kpz.Fibre

/-! ### Matrices in a basis -/

section Mat

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma conj_cancel {u : Matrix m m ℂ} (hu : uᴴ * u = 1) (X : Matrix m m ℂ) :
    uᴴ * (u * X * uᴴ) * u = X := by
  simp only [Matrix.mul_assoc]
  rw [hu, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul]

lemma conj_cancel' {u : Matrix m m ℂ} (hu : u * uᴴ = 1) (X : Matrix m m ℂ) :
    u * (uᴴ * X * u) * uᴴ = X := by
  simp only [Matrix.mul_assoc]
  rw [hu, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- `θ = W^* \bar W` is unitary. -/
lemma theta_unitary {W : Matrix m m ℂ} (hW : W * Wᴴ = 1) : (Wᴴ * cj W) * (Wᴴ * cj W)ᴴ = 1 := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (cj W),
    ← cj_conjTranspose, ← cj_mul, hW, cj_one, Matrix.one_mul, hW']

/-- `θ = W^* \bar W` undoes the conjugation of a matrix that is real in the basis `W`. -/
lemma conj_cj_of_real {W M : Matrix m m ℂ} (hW : W * Wᴴ = 1)
    (hM : cj (W * M * Wᴴ) = W * M * Wᴴ) : (Wᴴ * cj W) * cj M * (Wᴴ * cj W)ᴴ = M := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  rw [cj_mul, cj_mul, cj_conjTranspose] at hM
  calc (Wᴴ * cj W) * cj M * (Wᴴ * cj W)ᴴ = Wᴴ * (cj W * cj M * (cj W)ᴴ) * W := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hM, conj_cancel hW']

/-- A Hermitian diagonal matrix is real. -/
lemma isDiag_real {D : Matrix m m ℂ} (hH : Dᴴ = D) (hD : D.IsDiag) :
    D = diagonal fun x => ((D x x).re : ℂ) := by
  ext x x'
  by_cases h : x = x'
  · subst h
    rw [diagonal_apply_eq]
    have := congrFun (congrFun hH x) x
    rw [conjTranspose_apply, Complex.star_def] at this
    exact (Complex.conj_eq_iff_re.1 this).symm
  · rw [diagonal_apply_ne _ h, hD h]

lemma cj_of_herm_diag {D : Matrix m m ℂ} (hH : Dᴴ = D) (hD : D.IsDiag) : cj D = D := by
  rw [isDiag_real hH hD]
  ext x x'
  by_cases h : x = x'
  · subst h; simp [cj_apply, Complex.conj_ofReal]
  · simp [cj_apply, diagonal_apply_ne _ h]

/-- Two matrices that are diagonal in the same basis commute. -/
lemma commute_of_isDiag {u A B : Matrix m m ℂ} (hu : u * uᴴ = 1) (hA : (u * A * uᴴ).IsDiag)
    (hB : (u * B * uᴴ).IsDiag) : Commute A B := by
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hmul : ∀ X Y : Matrix m m ℂ, u * (X * Y) * uᴴ = (u * X * uᴴ) * (u * Y * uᴴ) := fun X Y => by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc uᴴ u, hu', Matrix.one_mul]
  show A * B = B * A
  rw [← conj_cancel hu' (A * B), ← conj_cancel hu' (B * A), hmul, hmul, ← hA.diagonal_diag,
    ← hB.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext x
  exact mul_comm _ _

/-- `W (h' P' - P' h') W^* = h P - P h` if `W h' W^* = h` and `W P' W^* = P`. -/
lemma conj_comm_sub {W h h' P P' : Matrix m m ℂ} (hW : Wᴴ * W = 1) (hh : W * h' * Wᴴ = h)
    (hP : W * P' * Wᴴ = P) : W * (h' * P' - P' * h') * Wᴴ = h * P - P * h := by
  have key : ∀ X : Matrix m m ℂ, Wᴴ * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [← hh, ← hP]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, key]

/-- A one-site matrix with the symmetries of lem:reality vanishes: `M^* = M`,
`θ \bar M θ^* = -M` for `θ = u^* \bar u`, and `g M g^* = M` for `g = u^* e^{iτ D_k} u`, where the
`D_k` are Hermitian, diagonal and separate the basis vectors. -/
theorem eq_zero_of_sym {r : ℕ} {u M : Matrix m m ℂ} (hu : u * uᴴ = 1) (D : Fin r → Matrix m m ℂ)
    (hDH : ∀ k, (D k)ᴴ = D k) (hDd : ∀ k x x', x ≠ x' → D k x x' = 0)
    (hsep : ∀ x x', (∀ k, D k x x = D k x' x') → x = x')
    (hH : Mᴴ = M) (hk : (uᴴ * cj u) * cj M * (uᴴ * cj u)ᴴ = -M)
    (hg : ∀ k (τ : ℝ), (uᴴ * expI (D k) τ * u) * M * (uᴴ * expI (D k) τ * u)ᴴ = M) : M = 0 := by
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  -- Hermitian in the basis `u`
  have hH' : (u * M * uᴴ)ᴴ = u * M * uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  -- imaginary in the basis `u`
  have hk' : cj (u * M * uᴴ) = -(u * M * uᴴ) := by
    have e1 : (uᴴ * cj u) * cj M * (uᴴ * cj u)ᴴ = uᴴ * cj (u * M * uᴴ) * u := by
      rw [cj_mul, cj_mul, cj_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1] at hk
    have := congrArg (fun Z => u * Z * uᴴ) hk
    rw [conj_cancel' hu] at this
    rw [this, Matrix.mul_neg, Matrix.neg_mul]
  -- torus invariance in the basis `u`
  have hg' : ∀ k (τ : ℝ), expI (D k) τ * (u * M * uᴴ) * (expI (D k) τ)ᴴ = u * M * uᴴ := by
    intro k τ
    have key : ∀ X : Matrix m m ℂ, u * (uᴴ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
    have := congrArg (fun Z => u * Z * uᴴ) (hg k τ)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, key, hu,
      Matrix.mul_one] at this
    simp only [Matrix.mul_assoc]
    exact this
  have hoff : ∀ x x', x ≠ x' → (u * M * uᴴ) x x' = 0 := by
    intro x x' hxx
    have hne : ¬ ∀ k, D k x x = D k x' x' := fun h => hxx (hsep x x' h)
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    obtain ⟨lam, hlam⟩ : ∃ lam : m → ℝ, D k = diagonal fun z => (lam z : ℂ) :=
      ⟨_, isDiag_real (hDH k) fun a b h => hDd k a b h⟩
    rw [hlam, diagonal_apply_eq, diagonal_apply_eq] at hk
    have hδ : lam x - lam x' ≠ 0 := sub_ne_zero.2 fun h => hk (by rw [h])
    set τ := Real.pi / (lam x - lam x') with hτdef
    have hτ : τ * lam x - τ * lam x' = Real.pi := by
      rw [← mul_sub, hτdef, div_mul_cancel₀ _ hδ]
    have hE := hg' k τ
    rw [hlam, expI_diagonal, diagonal_conjTranspose] at hE
    have h2 := congrFun (congrFun hE x) x'
    rw [mul_diagonal, diagonal_mul] at h2
    simp only [Pi.star_apply] at h2
    have hexp : Complex.I * ((τ : ℂ) * lam x) + (starRingEnd ℂ) (Complex.I * ((τ : ℂ) * lam x'))
        = Real.pi * Complex.I := by
      have hτ' : ((τ * lam x - τ * lam x' : ℝ) : ℂ) = Real.pi := by rw [hτ]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast at hτ'
      linear_combination Complex.I * hτ'
    have hph : Complex.exp (Complex.I * ((τ : ℂ) * lam x)) *
        star (Complex.exp (Complex.I * ((τ : ℂ) * lam x'))) = -1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, hexp, Complex.exp_pi_mul_I]
    linear_combination (-1 / 2 : ℂ) * h2 + ((u * M * uᴴ) x x' / 2) * hph
  have hdiag : ∀ x, (u * M * uᴴ) x x = 0 := by
    intro x
    have h1 := congrFun (congrFun hH' x) x
    have h2 := congrFun (congrFun hk' x) x
    rw [conjTranspose_apply] at h1
    rw [cj_apply, Matrix.neg_apply] at h2
    linear_combination (h2 - h1) / 2
  have h0 : u * M * uᴴ = 0 := by
    ext x x'
    by_cases h : x = x'
    · subst h; exact hdiag x
    · exact hoff x x' h
  rw [← conj_cancel hu' M, h0, Matrix.mul_zero, Matrix.zero_mul]

end Mat

/-! ### Two sites -/

section Two

variable {n : ℕ}

lemma tp_two (g : Matrix (Fin n) (Fin n) ℂ) :
    (tp g : Matrix (Cfg n 2) (Cfg n 2) ℂ) = toCfg (g ⊗ₖ g) := by
  ext c c'
  rw [toCfg_apply]
  simp [tp, tpv, Fin.prod_univ_two]

lemma cj_toCfg (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : cj (toCfg M) = toCfg (cj M) := by
  ext c c'
  simp [toCfg_apply, cj_apply]

lemma toCfg_neg (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : toCfg (-M) = -toCfg M := by
  ext c c'
  simp [toCfg_apply]

end Two

/-! ### The Lax family -/

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- The bond commutes with `π_V(z) ⊗ 1 + 1 ⊗ π_V(z)`. -/
lemma h_comm_act (S : Setting N n) (z : Fin N → ℝ) :
    Commute (S.V.act z ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S.V.act z)
      S.h := by
  show _ * _ = _ * _
  rw [act_kron_add S.V z, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, S.h_inv b]

lemma act_kron_herm {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α) (z : Fin N → ℝ) :
    (A.act z ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix α α ℂ) ⊗ₖ S.V.act z)ᴴ =
      A.act z ⊗ₖ 1 + 1 ⊗ₖ S.V.act z := by
  rw [conjTranspose_add, conjTranspose_kron, conjTranspose_kron, A.act_herm, S.V.act_herm,
    conjTranspose_one, conjTranspose_one]

/-- The torus elements `g_{k,τ} = e^{iτ π_V(H_k)}`. -/
def laxTorus (S : Setting N n) {r : ℕ} (H : Fin r → Fin N → ℝ) (p : Fin r × ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  expI (S.V.act (H p.1)) p.2

lemma laxTorus_unitary (S : Setting N n) {r : ℕ} (H : Fin r → Fin N → ℝ) :
    ∀ p, laxTorus S H p * (laxTorus S H p)ᴴ = 1 :=
  fun p => expI_unitary (S.V.act_herm _) p.2

/-- In a basis in which the `π_V(H_k)` are diagonal, so is `π_V(y)` for `y ∈ span H`. -/
lemma isDiag_span {u : Matrix (Fin n) (Fin n) ℂ} {r : ℕ} {H : Fin r → Fin N → ℝ}
    (hoff : ∀ k x x', x ≠ x' → (u * S.V.act (H k) * uᴴ) x x' = 0) {y : Fin N → ℝ}
    (hy : y ∈ Submodule.span ℝ (Set.range H)) : (u * S.V.act y * uᴴ).IsDiag := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    exact fun x x' h => hoff k x x' h
  | zero => rw [S.V.act_zero, Matrix.mul_zero, Matrix.zero_mul]; exact isDiag_zero
  | add z w _ _ hz hw => rw [S.V.act_add, Matrix.mul_add, Matrix.add_mul]; exact hz.add hw
  | smul c z _ hz => rw [S.V.act_smul, Matrix.mul_smul, Matrix.smul_mul]; exact hz.smul _

/-- `R_s(0)` is invariant under `ρ ⊗ g` for `ρ = e^{iτ π_s(z)}`, `g = e^{iτ π_V(z)}`. -/
lemma lax_gate_torus (F : LaxData S ι) (s : ℕ) (z : Fin N → ℝ) (τ : ℝ) :
    (expI ((F.aux s).act z) τ ⊗ₖ expI (S.V.act z) τ)ᴴ * F.R s 0 *
      (expI ((F.aux s).act z) τ ⊗ₖ expI (S.V.act z) τ) = F.R s 0 := by
  rw [laxR_eq, ← expI_kron]
  have hc : Commute (expI ((F.aux s).act z ⊗ₖ 1 + 1 ⊗ₖ S.V.act z) τ)
      (Rof (F.aux s) F.κX (F.c s) (F.W s) 0) :=
    commute_expI (Rof_comm_of (F.aux s) F.κX (F.c s) (F.W s) 0 _
      (Xof_comm_act (F.aux s) z)).symm τ
  rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, expI_unitary' (act_kron_herm _ z),
    Matrix.one_mul]

/-- `R_s(0)` is `i` times a real matrix in the sense `(V_s ⊗ θ)^* R (V_s ⊗ θ) = -\bar R`, from
`(V_s ⊗ θ) \bar Z_s (V_s ⊗ θ)^* = Z_s` (R6). -/
lemma lax_gate_kap (F : LaxData S ι) {s : ℕ} {Vs : Matrix (ι s) (ι s) ℂ}
    {θ : Matrix (Fin n) (Fin n) ℂ} (hVs : Vs * Vsᴴ = 1) (hθ : θ * θᴴ = 1)
    (hZ : (Vs ⊗ₖ θ) * cj (F.Z s) * (Vs ⊗ₖ θ)ᴴ = F.Z s) :
    (Vs ⊗ₖ θ)ᴴ * F.R s 0 * (Vs ⊗ₖ θ) = -cj (F.R s 0) := by
  have hK : (Vs ⊗ₖ θ) * (Vs ⊗ₖ θ)ᴴ = 1 := by
    rw [conjTranspose_kron, ← mul_kronecker_mul, hVs, hθ, one_kronecker_one]
  have hK' : (Vs ⊗ₖ θ)ᴴ * (Vs ⊗ₖ θ) = 1 := mul_eq_one_comm.mp hK
  have hZ' : (Vs ⊗ₖ θ)ᴴ * F.Z s * (Vs ⊗ₖ θ) = cj (F.Z s) := by
    calc (Vs ⊗ₖ θ)ᴴ * F.Z s * (Vs ⊗ₖ θ)
        = (Vs ⊗ₖ θ)ᴴ * ((Vs ⊗ₖ θ) * cj (F.Z s) * (Vs ⊗ₖ θ)ᴴ) * (Vs ⊗ₖ θ) := by rw [hZ]
      _ = cj (F.Z s) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Vs ⊗ₖ θ)ᴴ (Vs ⊗ₖ θ), hK', Matrix.one_mul, Matrix.mul_one]
  have hR : F.R s 0 = ((Real.sqrt (F.W s) : ℂ))⁻¹ • (Complex.I • F.Z s) := by
    simp [LaxData.R, LaxData.L]
  have hc : star ((Real.sqrt (F.W s) : ℂ))⁻¹ = ((Real.sqrt (F.W s) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [hR, cj_smul, cj_smul, hc, hI]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hZ', neg_smul, smul_neg, neg_neg]

/-- `𝗑 ∈ ℛ`: the current is Hermitian, imaginary in the basis `u` and torus invariant. -/
theorem lax_xv_mem [NeZero n] {u : Matrix (Fin n) (Fin n) ℂ} (hu : u * uᴴ = 1) {r : ℕ}
    {H : Fin r → Fin N → ℝ}
    (hreal : ∀ i i', (((u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ) i i').im = 0)
    (hoff : ∀ k x x', x ≠ x' → (u * S.V.act (H k) * uᴴ) x x' = 0)
    {y : Fin N → ℝ} (hy : y ∈ Submodule.span ℝ (Set.range H)) :
    (bondOf S).xv (S.V.act y) ∈ SymSet (theta_unitary hu) (laxTorus_unitary S H) := by
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hθ := theta_unitary hu
  have hqd : (u * S.V.act y * uᴴ).IsDiag := isDiag_span hoff hy
  have hqH : (u * S.V.act y * uᴴ)ᴴ = u * S.V.act y * uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S.V.act_herm,
      Matrix.mul_assoc]
  have hqr : (uᴴ * cj u) * cj (S.V.act y) * (uᴴ * cj u)ᴴ = S.V.act y :=
    conj_cj_of_real hu (cj_of_herm_diag hqH hqd)
  have huu : (u ⊗ₖ u) * (u ⊗ₖ u)ᴴ = 1 := by
    rw [conjTranspose_kron, ← mul_kronecker_mul, hu, one_kronecker_one]
  have hhr : cj ((u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ) = (u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ := by
    ext i i'
    rw [cj_apply, Complex.star_def]
    exact Complex.conj_eq_iff_im.2 (hreal i i')
  have hθθ : (uᴴ * cj u) ⊗ₖ (uᴴ * cj u) = (u ⊗ₖ u)ᴴ * cj (u ⊗ₖ u) := by
    rw [conjTranspose_kron, cj_kron, mul_kronecker_mul]
  have hhθ : ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u)) * cj S.h * ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u))ᴴ = S.h := by
    rw [hθθ]; exact conj_cj_of_real huu hhr
  -- `κ`: `(θ ⊗ θ) \bar j (θ ⊗ θ)^* = -j`
  have hCK : ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u)) * cj (curOf S y) *
      ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u))ᴴ = -curOf S y := by
    have hW : ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u))ᴴ * ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u)) = 1 := by
      refine mul_eq_one_comm.mp ?_
      rw [conjTranspose_kron, ← mul_kronecker_mul, hθ, one_kronecker_one]
    have hP : ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u)) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ cj (S.V.act y)) *
        ((uᴴ * cj u) ⊗ₖ (uᴴ * cj u))ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S.V.act y := by
      rw [conjTranspose_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hθ, hqr]
    unfold curOf
    rw [cj_smul, cj_sub, cj_mul, cj_mul, cj_kron, cj_one, Matrix.mul_smul, Matrix.smul_mul,
      conj_comm_sub hW hhθ hP, Complex.star_def, Complex.conj_I, neg_smul]
  -- the torus: `(g ⊗ g) j (g ⊗ g)^* = j`
  have hCg : ∀ p, (laxTorus S H p ⊗ₖ laxTorus S H p) * curOf S y *
      (laxTorus S H p ⊗ₖ laxTorus S H p)ᴴ = curOf S y := by
    intro p
    have hg := laxTorus_unitary S H p
    have hG : (laxTorus S H p ⊗ₖ laxTorus S H p) * (laxTorus S H p ⊗ₖ laxTorus S H p)ᴴ = 1 := by
      rw [conjTranspose_kron, ← mul_kronecker_mul, hg, one_kronecker_one]
    have hG' := mul_eq_one_comm.mp hG
    have hE : laxTorus S H p ⊗ₖ laxTorus S H p =
        expI (S.V.act (H p.1) ⊗ₖ 1 + 1 ⊗ₖ S.V.act (H p.1)) p.2 := (expI_kron _ _ _).symm
    have hh : (laxTorus S H p ⊗ₖ laxTorus S H p) * S.h * (laxTorus S H p ⊗ₖ laxTorus S H p)ᴴ =
        S.h := by
      rw [hE, (commute_expI (h_comm_act S (H p.1)) p.2).eq, Matrix.mul_assoc,
        expI_unitary (act_kron_herm S.V (H p.1)), Matrix.mul_one]
    have hq : laxTorus S H p * S.V.act y * (laxTorus S H p)ᴴ = S.V.act y := by
      have hcm : Commute (S.V.act (H p.1)) (S.V.act y) :=
        commute_of_isDiag hu (fun x x' h => hoff p.1 x x' h) hqd
      unfold laxTorus
      rw [(commute_expI hcm p.2).eq, Matrix.mul_assoc, expI_unitary (S.V.act_herm _),
        Matrix.mul_one]
    have hP : (laxTorus S H p ⊗ₖ laxTorus S H p) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S.V.act y) *
        (laxTorus S H p ⊗ₖ laxTorus S H p)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S.V.act y := by
      rw [conjTranspose_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hg, hq]
    unfold curOf
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_comm_sub hG' hh hP]
  have hxv : (bondOf S).xv (S.V.act y) =
      (((Real.sqrt (chi (S.V.act y)))⁻¹ : ℝ) : ℂ) • emb 0 2 (toCfg (curOf S y)) := by
    unfold Bond.xv Bond.jv
    rw [jcur2_bondOf, Complex.ofReal_inv]
  rw [hxv]
  refine smul_mem_SymSet ⟨?_, ?_, fun p => ?_⟩ _
  · rw [Adj_emb, ← jcur2_bondOf, Bond.jcur2_conjTranspose (S.V.act_herm y)]
  · rw [Kap_emb, tp_two, tp_two, cj_toCfg, ← toCfg_mul, ← toCfg_mul, ← conjTranspose_kron, hCK,
      toCfg_neg, emb_neg]
  · rw [Gam_emb, tp_two, tp_two, ← toCfg_mul, ← toCfg_mul, ← conjTranspose_kron, hCg]

/-- A one-site matrix with the symmetries of `ℛ` vanishes. -/
theorem lax_oneSite {u : Matrix (Fin n) (Fin n) ℂ} (hu : u * uᴴ = 1) {r : ℕ}
    {H : Fin r → Fin N → ℝ}
    (hoff : ∀ k x x', x ≠ x' → (u * S.V.act (H k) * uᴴ) x x' = 0)
    (hsep : ∀ x x', (∀ k, (u * S.V.act (H k) * uᴴ) x x = (u * S.V.act (H k) * uᴴ) x' x') → x = x')
    (M : Matrix (Fin n) (Fin n) ℂ) (hH : Mᴴ = M) (hk : (uᴴ * cj u) * cj M * (uᴴ * cj u)ᴴ = -M)
    (hg : ∀ p, laxTorus S H p * M * (laxTorus S H p)ᴴ = M) : M = 0 := by
  have hu' : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  refine eq_zero_of_sym hu (fun k => u * S.V.act (H k) * uᴴ) (fun k => ?_) hoff hsep hH hk
    (fun k τ => ?_)
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S.V.act_herm,
      Matrix.mul_assoc]
  · have e : uᴴ * expI (u * S.V.act (H k) * uᴴ) τ * u = laxTorus S H (k, τ) := by
      have := expI_conj (u := uᴴ) (by rw [conjTranspose_conjTranspose]; exact hu')
        (u * S.V.act (H k) * uᴴ) τ
      rw [conjTranspose_conjTranspose, conj_cancel hu'] at this
      exact this
    rw [e]
    exact hg (k, τ)

/-- **lem:reality for every Lax family** (proof of thm:lax-family, from (R6)): for the
antiunitary `κ` and the torus `g_{k,τ}` of (R6), the set `ℛ = SymSet` contains `𝗑`, is stable
under `E_Λ T_t`, `E_Λ T_t^*` and averages, and its elements lie in `ℋ_0` with no one-site part. -/
theorem lax_reality [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF4 : F.R4) {y : Fin N → ℝ}
    (hF6 : F.R6 y) :
    ∃ (θ : Matrix (Fin n) (Fin n) ℂ) (hθ : θ * θᴴ = 1) (K : Type)
      (g : K → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ k, g k * (g k)ᴴ = 1),
      (bondOf S).xv (S.V.act y) ∈ SymSet hθ hg ∧ RowStable (laxFam F hF1 hF4) (SymSet hθ hg) ∧
      ∀ Y ∈ SymSet hθ hg, Y ∈ H0 ∧ ∀ x : ℤ, NoOneSite x Y := by
  obtain ⟨u, hu, r, H, hreal, hoff, hsep, hy, hV⟩ := hF6
  refine ⟨uᴴ * cj u, theta_unitary hu, Fin r × ℝ, laxTorus S H, laxTorus_unitary S H,
    lax_xv_mem hu hreal hoff hy, ?_, fun Y hY => symSet_noOneSite
      (fun M hH hk hg => lax_oneSite hu hoff hsep M hH hk hg) hY⟩
  refine rowStable_SymSet _ (fun t => ?_) (fun t p => ?_)
  · obtain ⟨Vs, hVs, -, hZ⟩ := hV (max t 1) (le_max_right t 1)
    exact ⟨Vs, hVs, lax_gate_kap F hVs (theta_unitary hu) hZ⟩
  · exact ⟨expI ((F.aux (max t 1)).act (H p.1)) p.2, expI_unitary ((F.aux _).act_herm _) _,
      lax_gate_torus F (max t 1) (H p.1) p.2⟩

lemma prodOp_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T T' : ℕ → E →L[ℂ] E} {G : List (ℕ × ℕ)} (h : ∀ p ∈ G, T p.1 = T' p.1) :
    prodOp T G = prodOp T' G := by
  induction G with
  | nil => rfl
  | cons p G ih =>
    simp only [prodOp]
    rw [h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- **prop:localize-products for every Lax family**, in the fibre at every `k`: for products
`𝒢` of Fejér averages of the rows `T_s(k)` with `cost 𝒢 ≤ Υ`, `𝒢^*𝒢 𝗑_k` is within `Υ^{-β}` of
the fibre of a vector `O` supported in an interval of length
`R ≤ max(2, C_loc β (log Υ)² (1 + cost 𝒢))`, with `O ∈ ℋ_0` and without one-site part (from
prop:absorption, `lax_absorbs`, and lem:reality, `lax_reality`). -/
theorem lax_localize [NeZero n] (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F)
    (hy : y ≠ 0) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (k : ℝ) (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
      ∃ (a : ℤ) (R : ℕ) (O : Hs n), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        O ∈ H0 ∧ (∀ x : ℤ, NoOneSite x O) ∧
        ‖ContinuousLinearMap.adjoint (prodOp (laxRow F hF 0 k) G)
            (prodOp (laxRow F hF 0 k) G ((bondOf S).xk (S.V.act y) k)) - fibK k O‖ ≤
          ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨θ, hθ, K, g, hg, hx, hRS, hO⟩ := lax_reality F hF.r1 hF.r4 hF.r6
  obtain ⟨C, c, hC, hc, hA⟩ := lax_absorbs F hF.r1 hF.r4 hF.r5
  obtain ⟨Cloc, hCloc, h⟩ := localize_fib hRS (fun t Y hY => smul_mem_SymSet hY t) hA
    (laxFam_skew F hF.r1 hF.r4) hC hc (M := ‖(bondOf S).xv (S.V.act y)‖ + 1) (by positivity)
  refine ⟨Cloc, hCloc, fun k G β Υ hG hβ hΥ hcost hs => ?_⟩
  obtain ⟨a, R, O, h1, h2, h3, -, h5, h6⟩ := h k G β Υ hG hβ hΥ hcost hs _ Bond.xv_mem
    (Bond.xv_mem_H0 (bondOf_conserves S y hy)) (by linarith) hx
  have hP : prodOp (fun s => ((laxFam F hF.r1 hF.r4).G s).Tf k) G = prodOp (laxRow F hF 0 k) G := by
    refine prodOp_congr fun p hp => ?_
    have hs : 1 ≤ p.1 := (hG p hp).1
    have := nonempty_aux F hF.r4 hs
    rw [laxRow_of F hF 0 k hs]
    exact laxFam_transport (fun _ _ _ _ G => G.Tf k) F hF.r1 hF.r4 hs
  obtain ⟨hO0, hO1⟩ := hO O h5
  refine ⟨a, R, O, h1, h2, h3, hO0, hO1, ?_⟩
  rw [← hP]
  exact h6

end Lax

end Kpz.LaxFamily
