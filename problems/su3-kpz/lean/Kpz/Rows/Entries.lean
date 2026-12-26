import Kpz.Rows.Channel
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Block matrices over a site, and channels that are self-adjoint on a subspace

An operator on `ℂ^α ⊗ ℂ^d` is a `d × d` matrix with entries `ent X a b` in `End(ℂ^α)`. This file contains the rules
for these entries and two general facts used for the rows of explicit gates.

* `commutator_of_entries`: a relation between a bond and products of gates over two sites follows from its entries.
* `matrix_moments`: a linear map `T` of matrices which is self-adjoint on a subspace `S` for the trace inner product
  has numbers `ν_i` and weights `p_i ≥ 0` with `Tr(Q^* T^n Q) = Σ_i p_i ν_i^n` for `Q ∈ S`. Bounds of the quadratic
  form of `T` on `S` are bounds for the `ν_i`.
-/

noncomputable section

open Matrix Finset Kpz.Lax
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.LaxFamily

section Entries

variable {α κ : Type}

/-- The entry of an operator on `ℂ^α ⊗ ℂ^κ` in the row `a` and the column `b`. -/
def ent (X : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : Matrix α α ℂ :=
  Matrix.of fun i i' => X (i, a) (i', b)

lemma ent_apply (X : Matrix (α × κ) (α × κ) ℂ) (a b : κ) (i i' : α) : ent X a b i i' = X (i, a) (i', b) := rfl

lemma ext_ent {X Y : Matrix (α × κ) (α × κ) ℂ} (h : ∀ a b, ent X a b = ent Y a b) : X = Y := by
  ext ⟨i, a⟩ ⟨i', b⟩
  exact congrFun (congrFun (h a b) i) i'

lemma ent_add (X Y : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : ent (X + Y) a b = ent X a b + ent Y a b := rfl

lemma ent_sub (X Y : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : ent (X - Y) a b = ent X a b - ent Y a b := rfl

lemma ent_smul (c : ℂ) (X : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : ent (c • X) a b = c • ent X a b := rfl

lemma ent_conjTranspose (X : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : ent Xᴴ a b = (ent X b a)ᴴ := rfl

variable [Fintype α] [Fintype κ]

lemma ent_mul (X Y : Matrix (α × κ) (α × κ) ℂ) (a b : κ) : ent (X * Y) a b = ∑ c, ent X a c * ent Y c b := by
  ext i i'
  rw [ent_apply, Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
  rfl

variable [DecidableEq α] [DecidableEq κ]

lemma ent_one (a b : κ) : ent (1 : Matrix (α × κ) (α × κ) ℂ) a b = if a = b then 1 else 0 := by
  ext i i'
  rw [ent_apply, Matrix.one_apply]
  by_cases h : a = b <;> by_cases h' : i = i' <;> simp [h, h', Matrix.one_apply]

lemma ent_aux (M : Matrix α α ℂ) (a b : κ) : ent (auxHom α κ M) a b = if a = b then M else 0 := by
  ext i i'
  rw [ent_apply, auxHom_apply, kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma ent_site (q : Matrix κ κ ℂ) (a b : κ) : ent (siteHom α κ q) a b = q a b • 1 := by
  ext i i'
  rw [ent_apply, siteHom_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma ptrS_eq_sum (X : Matrix (α × κ) (α × κ) ℂ) : ptrS X = (Fintype.card κ : ℂ)⁻¹ • ∑ a, ent X a a := by
  ext i i'
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl

lemma ptrS_star (X : Matrix (α × κ) (α × κ) ℂ) : (ptrS X)ᴴ = ptrS Xᴴ := by
  rw [ptrS_eq_sum, ptrS_eq_sum, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  rfl

/-- Entries of the product of operators on two different sites. -/
lemma pair_entry (X Y : Matrix (α × κ) (α × κ) ℂ) (i i' : α) (a b c e : κ) :
    (emb13 (κ := κ) X * emb12 (κ' := κ) Y) (i, a, c) (i', b, e) = (ent X c e * ent Y a b) i i' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, emb13_apply, emb12_apply, ent, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [ite_eq_right (Ne.symm hx)]; ring) (by simp),
    Finset.sum_eq_single e (fun y _ hy => by rw [ite_eq_right hy]; ring) (by simp)]
  simp

lemma bond_mul_entry (h : Matrix (κ × κ) (κ × κ) ℂ) (X : Matrix (α × κ × κ) (α × κ × κ) ℂ) (i i' : α) (a c : κ)
    (p : κ × κ) : (emb23 (ι := α) h * X) (i, a, c) (i', p) = ∑ y : κ × κ, h (a, c) y * X (i, y) (i', p) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj =>
    Finset.sum_eq_zero fun y _ => by
      change (if i = j then (1 : ℂ) else 0) * h (a, c) y * _ = 0
      rw [ite_eq_right (Ne.symm hj)]; ring) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if i = i then (1 : ℂ) else 0) * h (a, c) y * _ = _
  rw [ite_eq_left rfl, one_mul]

lemma mul_bond_entry (h : Matrix (κ × κ) (κ × κ) ℂ) (X : Matrix (α × κ × κ) (α × κ × κ) ℂ) (i i' : α) (p : κ × κ)
    (b e : κ) : (X * emb23 (ι := α) h) (i, p) (i', b, e) = ∑ y : κ × κ, X (i, p) (i', y) * h y (b, e) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i' (fun j _ hj =>
    Finset.sum_eq_zero fun y _ => by
      change _ * ((if j = i' then (1 : ℂ) else 0) * h y (b, e)) = 0
      rw [ite_eq_right hj]; ring) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ * ((if i' = i' then (1 : ℂ) else 0) * h y (b, e)) = _
  rw [ite_eq_left rfl, one_mul]

/-- The commutator of a bond with a product over two sites, from its entries. -/
lemma commutator_of_entries {h : Matrix (κ × κ) (κ × κ) ℂ} {X Y X₁ Y₁ X₂ Y₂ : Matrix (α × κ) (α × κ) ℂ} {w : ℂ}
    (H : ∀ a c b e : κ, ∑ y : κ × κ, h (a, c) y • (ent X y.2 e * ent Y y.1 b)
        - ∑ y : κ × κ, h y (b, e) • (ent X c y.2 * ent Y a y.1)
        = w • (ent X₁ c e * ent Y₁ a b - ent X₂ c e * ent Y₂ a b)) :
    emb23 h * (emb13 X * emb12 Y) - emb13 X * emb12 Y * emb23 h
      = w • (emb13 X₁ * emb12 Y₁ - emb13 X₂ * emb12 Y₂) := by
  ext ⟨i, a, c⟩ ⟨i', b, e⟩
  have h1 := congrFun (congrFun (H a c b e) i) i'
  rw [Matrix.sub_apply, bond_mul_entry, mul_bond_entry, Matrix.smul_apply, Matrix.sub_apply, pair_entry, pair_entry]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← h1]
  congr 1
  · exact Finset.sum_congr rfl fun y _ => by rw [← pair_entry]
  · exact Finset.sum_congr rfl fun y _ => by rw [← pair_entry, mul_comm]

lemma aux_mul_ptrS (M : Matrix α α ℂ) (X : Matrix (α × κ) (α × κ) ℂ) : ptrS (auxHom α κ M * X) = M * ptrS X := by
  rw [ptrS_eq_sum, ptrS_eq_sum, mul_smul_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [ent_mul, sum_eq_single a (fun b _ hb => by rw [ent_aux, ite_eq_right (Ne.symm hb), zero_mul]) (by simp), ent_aux,
    ite_eq_left rfl]

lemma ptrS_mul_aux (M : Matrix α α ℂ) (X : Matrix (α × κ) (α × κ) ℂ) : ptrS (X * auxHom α κ M) = ptrS X * M := by
  rw [ptrS_eq_sum, ptrS_eq_sum, smul_mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [ent_mul, sum_eq_single a (fun b _ hb => by rw [ent_aux, ite_eq_right hb, mul_zero]) (by simp), ent_aux,
    ite_eq_left rfl]

lemma ptrS_site_comm (q : Matrix κ κ ℂ) (X : Matrix (α × κ) (α × κ) ℂ) :
    ptrS (siteHom α κ q * X) = ptrS (X * siteHom α κ q) := by
  rw [ptrS_eq_sum, ptrS_eq_sum]
  congr 1
  simp only [ent_mul, ent_site, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [sum_comm]

lemma trace_aux_mul [Nonempty κ] (M : Matrix α α ℂ) (X : Matrix (α × κ) (α × κ) ℂ) :
    trace (auxHom α κ M * X) = (Fintype.card κ : ℂ) * trace (M * ptrS X) := by
  rw [← aux_mul_ptrS, trace_ptrS, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

end Entries

/-- If a gate conserves the total charge `Q + q`, its channel commutes with the commutator with `Q`. -/
lemma channel_bracket {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} (G : Gate α d) {Q : Matrix α α ℂ}
    {q : Matrix (Fin d) (Fin d) ℂ} (hC : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) (A : Matrix α α ℂ) :
    G.channel (Q * A - A * Q) = Q * G.channel A - G.channel A * Q := by
  have h0 : ∀ M, G.channel M = ptrS (G.Rᴴ * auxHom α (Fin d) M * G.R) := fun M => by
    unfold Gate.channel Gate.Phi
    rw [map_one, one_mul, mul_one]
  obtain ⟨T, hT⟩ : ∃ T, T = auxHom α (Fin d) Q + siteHom α (Fin d) q := ⟨_, rfl⟩
  rw [← hT] at hC
  have h1 : G.Rᴴ * T = T * G.Rᴴ := by
    calc G.Rᴴ * T = G.Rᴴ * (T * G.R) * G.Rᴴ := by rw [mul_assoc, mul_assoc, G.unit_right, mul_one]
      _ = T * G.Rᴴ := by rw [← hC.eq, ← mul_assoc, G.unit_left, one_mul]
  have h2 : auxHom α (Fin d) (Q * A - A * Q) = T * auxHom α (Fin d) A - auxHom α (Fin d) A * T := by
    have h := aux_site_comm (α := α) (β := Fin d) A q
    rw [hT, map_sub, map_mul, map_mul, add_mul, mul_add, h]; abel
  have h3 : G.Rᴴ * auxHom α (Fin d) (Q * A - A * Q) * G.R =
      T * (G.Rᴴ * auxHom α (Fin d) A * G.R) - G.Rᴴ * auxHom α (Fin d) A * G.R * T := by
    rw [h2, mul_sub, sub_mul]
    congr 1
    · rw [← mul_assoc, h1]; simp only [mul_assoc]
    · rw [mul_assoc, mul_assoc, ← hC.eq]; simp only [mul_assoc]
  rw [h0, h0, h3, ptrS_sub, hT, add_mul, mul_add, ptrS_add, ptrS_add, aux_mul_ptrS, ptrS_mul_aux, ptrS_site_comm]
  abel

/-! ### The trace norm -/

section Squares

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The sum of the squares of the entries. -/
def hs (A : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma trace_star_self (A : Matrix ι ι ℂ) : trace (Aᴴ * A) = (hs A : ℂ) := by
  rw [Matrix.trace, hs, sum_comm]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma hs_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hs A := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

lemma hs_pos {A : Matrix ι ι ℂ} (hA : A ≠ 0) : 0 < hs A := by
  refine lt_of_le_of_ne (hs_nonneg A) fun h => hA ?_
  ext i j
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).1 h.symm i (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (mem_univ j)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

lemma hs_smul (c : ℂ) (A : Matrix ι ι ℂ) : hs (c • A) = ‖c‖ ^ 2 * hs A := by
  unfold hs
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

/-- `Tr|X|² = Σ_{a,b} Tr|X_{ab}|²`. -/
lemma hs_entries (X : Matrix (ι × κ) (ι × κ) ℂ) : hs X = ∑ a, ∑ b, hs (ent X a b) := by
  unfold hs
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type_right]
  rw [sum_comm]
  rfl

/-- The adjoint of the commutator with `X` is the commutator with `X^*`. -/
lemma trace_bracket (X A Y : Matrix ι ι ℂ) :
    trace ((X * A - A * X)ᴴ * Y) = trace (Aᴴ * (Xᴴ * Y - Y * Xᴴ)) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    mul_assoc Xᴴ, trace_mul_comm Xᴴ, mul_assoc]

/-- `Tr|[Z, X]|² = 2c Tr|X|² - 2 Tr(X^* Z X Z)` for a Hermitian `Z` with `Z² = c`. -/
lemma hs_bracket [DecidableEq ι] {Z : Matrix ι ι ℂ} {c : ℝ} (hZ : Zᴴ = Z) (hZ2 : Z * Z = (c : ℂ) • 1) (X : Matrix ι ι ℂ) :
    (hs (Z * X - X * Z) : ℂ) = 2 * c * hs X - 2 * trace (Xᴴ * Z * X * Z) := by
  rw [← trace_star_self, trace_bracket, hZ, mul_sub, sub_mul, mul_sub, ← mul_assoc Z Z, hZ2, smul_one_mul, mul_assoc X Z Z,
    hZ2, mul_smul_one, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, mul_smul_comm, trace_smul, trace_star_self,
    smul_eq_mul]
  simp only [← mul_assoc]
  ring

lemma hs_anti [DecidableEq ι] {Z : Matrix ι ι ℂ} {c : ℝ} (hZ : Zᴴ = Z) (hZ2 : Z * Z = (c : ℂ) • 1) (X : Matrix ι ι ℂ) :
    (hs (Z * X + X * Z) : ℂ) = 2 * c * hs X + 2 * trace (Xᴴ * Z * X * Z) := by
  have h1 : trace (Z * Xᴴ * (Z * X)) = trace (Xᴴ * Z * X * Z) := by
    rw [mul_assoc, trace_mul_comm]; simp only [mul_assoc]
  have h2 : trace (Z * Xᴴ * (X * Z)) = c * hs X := by
    rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc X, hZ2, mul_smul_one, mul_smul_comm, trace_smul, trace_star_self,
      smul_eq_mul]
  have h3 : trace (Xᴴ * Z * (Z * X)) = c * hs X := by
    rw [mul_assoc, ← mul_assoc Z Z, hZ2, smul_one_mul, mul_smul_comm, trace_smul, trace_star_self, smul_eq_mul]
  rw [← trace_star_self, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hZ, add_mul, mul_add, mul_add, trace_add,
    trace_add, trace_add, h1, h2, h3, ← mul_assoc]
  ring

lemma trace_affine {c e : ℂ} (hc : star c = c) (he : star e = e) {A B P P' : Matrix ι ι ℂ}
    (h : trace (Pᴴ * B) = trace (Aᴴ * P')) :
    trace ((c • (e • A + P))ᴴ * B) = trace (Aᴴ * (c • (e • B + P'))) := by
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, hc, he, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    trace_smul, trace_smul, trace_add, trace_add, h, smul_mul_assoc, mul_smul_comm]

lemma trace_affine' (c e : ℂ) {A B P P' : Matrix ι ι ℂ} (h : trace (P * B) = trace (A * P')) :
    trace (c • (e • A + P) * B) = trace (A * (c • (e • B + P'))) := by
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, trace_smul, trace_smul, trace_add, trace_add, h, smul_mul_assoc,
    mul_smul_comm]

end Squares

/-! ### Moments of a self-adjoint map -/

/-- The moments of a vector under a symmetric operator. -/
theorem symmetric_moments {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (x : V) :
    ∃ (κ : Type) (_ : Fintype κ) (ν p : κ → ℝ), (∀ i, 0 ≤ p i) ∧
      (∀ n : ℕ, ⟪x, (T ^ n) x⟫_ℂ = ∑ i, (p i : ℂ) * (ν i : ℂ) ^ n) ∧
      (∀ i, ∃ y, y ≠ 0 ∧ T y = (ν i : ℂ) • y) := by
  let b := hT.eigenvectorBasis rfl
  have h1 : ∀ i, T (b i) = (hT.eigenvalues rfl i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have h2 : ∀ (n : ℕ) i, (T ^ n) (b i) = ((hT.eigenvalues rfl i : ℂ) ^ n) • b i := fun n i => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]
  refine ⟨Fin (Module.finrank ℂ V), inferInstance, hT.eigenvalues rfl, fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2, fun i => sq_nonneg _,
    fun n => ?_, fun i => ⟨b i, b.orthonormal.ne_zero i, h1 i⟩⟩
  have h3 : (T ^ n) x = ∑ i, ⟪b i, x⟫_ℂ • (((hT.eigenvalues rfl i : ℂ) ^ n) • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h2, b.repr_apply_apply]
  rw [h3, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (b i)]
  have h4 : ⟪b i, x⟫_ℂ * conj ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← h4]; ring

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Matrices with the trace inner product. -/
def vecE : Matrix α α ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (α × α) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma inner_vecE (A B : Matrix α α ℂ) : ⟪vecE A, vecE B⟫_ℂ = trace (Aᴴ * B) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]; rfl

/-- **The moments of a matrix under a map which is self-adjoint on a subspace.** -/
theorem matrix_moments {T : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} {S : Submodule ℂ (Matrix α α ℂ)}
    (hS : ∀ A ∈ S, T A ∈ S) (hT : ∀ A ∈ S, ∀ B ∈ S, trace ((T A)ᴴ * B) = trace (Aᴴ * T B))
    {Q : Matrix α α ℂ} (hQ : Q ∈ S) :
    ∃ (κ : Type) (_ : Fintype κ) (ν p : κ → ℝ), (∀ i, 0 ≤ p i) ∧
      (∀ n : ℕ, trace (Qᴴ * T^[n] Q) = ∑ i, (p i : ℂ) * (ν i : ℂ) ^ n) ∧
      (∀ i, ∃ A ∈ S, A ≠ 0 ∧ T A = (ν i : ℂ) • A) := by
  let V : Submodule ℂ (EuclideanSpace ℂ (α × α)) := S.map vecE.toLinearMap
  let T₀ : EuclideanSpace ℂ (α × α) →ₗ[ℂ] EuclideanSpace ℂ (α × α) :=
    vecE.toLinearMap ∘ₗ T ∘ₗ vecE.symm.toLinearMap
  have e0 : ∀ A, T₀ (vecE A) = vecE (T A) := fun A => by
    show vecE (T (vecE.symm (vecE A))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hV : ∀ v ∈ V, T₀ v ∈ V := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨T A, hS A hA, (e0 A).symm⟩
  let T₁ : V →ₗ[ℂ] V := T₀.restrict hV
  have hsym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := V) T₁ := by
    rintro ⟨_, A, hA, rfl⟩ ⟨_, B, hB, rfl⟩
    show ⟪T₀ (vecE A), vecE B⟫_ℂ = ⟪vecE A, T₀ (vecE B)⟫_ℂ
    rw [e0, e0, inner_vecE, inner_vecE]
    exact hT A hA B hB
  obtain ⟨κ, hκ, ν, p, hp, hm, he⟩ := symmetric_moments hsym ⟨vecE Q, Q, hQ, rfl⟩
  refine ⟨κ, hκ, ν, p, hp, fun n => ?_, fun i => ?_⟩
  · rw [← hm n, ← inner_vecE]
    have h : ∀ n : ℕ, (((T₁ ^ n) ⟨vecE Q, Q, hQ, rfl⟩ : V) : EuclideanSpace ℂ (α × α)) = vecE (T^[n] Q) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← e0, ← ih]; rfl
    show _ = ⟪vecE Q, (((T₁ ^ n) ⟨vecE Q, Q, hQ, rfl⟩ : V) : EuclideanSpace ℂ (α × α))⟫_ℂ
    rw [h]
  · obtain ⟨⟨_, A, hA, rfl⟩, hne, hy⟩ := he i
    refine ⟨A, hA, fun h => hne (Subtype.ext (by show vecE A = 0; rw [h, map_zero])), ?_⟩
    have h : T₀ (vecE A) = (ν i : ℂ) • vecE A := congrArg Subtype.val hy
    rw [e0, ← map_smul] at h
    exact vecE.injective h

end Kpz.Rows
