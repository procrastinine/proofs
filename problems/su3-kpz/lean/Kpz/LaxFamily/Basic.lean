import Kpz.LaxFamily.Defs

/-!
# Partial traces and tensor embeddings: basic identities

Calculus for the normalized partial traces `trR`, `trL`, `trMid` and the embeddings `emb12`,
`emb13`, `emb23` of `Kpz.LaxFamily.Defs`, and first consequences of the axioms of `LieAlg` and
`Rep` (the represented generators are traceless; the Casimir acts on `π(y)` as `C_adj`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

section Tensor

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-! ### Entry formulas -/


lemma trR_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (a a' : ι) :
    trR M a a' = (Fintype.card κ : ℂ)⁻¹ * ∑ x, M (a, x) (a', x) := rfl
lemma trL_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (x x' : κ) :
    trL M x x' = (Fintype.card ι : ℂ)⁻¹ * ∑ a, M (a, x) (a, x') := rfl

lemma kron1_mul_apply (M : Matrix ι ι ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) (a a' : ι) (x x' : κ) :
    ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) (a, x) (a', x') = ∑ b, M a b * Z (b, x) (a', x') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma mul_kron1_apply (Z : Matrix (ι × κ) (ι × κ) ℂ) (M : Matrix ι ι ℂ) (a a' : ι) (x x' : κ) :
    (Z * (M ⊗ₖ (1 : Matrix κ κ ℂ))) (a, x) (a', x') = ∑ b, Z (a, x) (b, x') * M b a' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma onekron_mul_apply (Y : Matrix κ κ ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) (a a' : ι) (x x' : κ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ Y) * Z) (a, x) (a', x') = ∑ y, Y x y * Z (a, y) (a', x') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma mul_onekron_apply (Z : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ κ ℂ) (a a' : ι) (x x' : κ) :
    (Z * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)) (a, x) (a', x') = ∑ y, Z (a, x) (a', y) * Y y x' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma trR_kron (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) : trR (M ⊗ₖ N) = ntr N • M := by
  ext a a'
  simp only [trR_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, ntr, trace, diag_apply,
    ← Finset.mul_sum]
  ring

lemma trR_kron_mul (M : Matrix ι ι ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    trR ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) = M * trR Z := by
  ext a a'
  simp only [trR_apply, kron1_mul_apply]
  simp only [Matrix.mul_apply, trR_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma trR_mul_kron (Z : Matrix (ι × κ) (ι × κ) ℂ) (M : Matrix ι ι ℂ) :
    trR (Z * (M ⊗ₖ (1 : Matrix κ κ ℂ))) = trR Z * M := by
  ext a a'
  simp only [trR_apply, mul_kron1_apply]
  simp only [Matrix.mul_apply, trR_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma trL_one_kron_mul (Y : Matrix κ κ ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    trL (((1 : Matrix ι ι ℂ) ⊗ₖ Y) * Z) = Y * trL Z := by
  ext x x'
  simp only [trL_apply, onekron_mul_apply]
  simp only [Matrix.mul_apply, trL_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma trL_mul_one_kron (Z : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ κ ℂ) :
    trL (Z * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)) = trL Z * Y := by
  ext x x'
  simp only [trL_apply, mul_onekron_apply]
  simp only [Matrix.mul_apply, trL_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma trL_kron_one_comm (M : Matrix ι ι ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    trL ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) = trL (Z * (M ⊗ₖ (1 : Matrix κ κ ℂ))) := by
  ext x x'
  simp only [trL_apply, kron1_mul_apply, mul_kron1_apply]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  ring

lemma trL_kron (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) : trL (M ⊗ₖ N) = ntr M • N := by
  ext x x'
  simp only [trL_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, ntr, trace, diag_apply,
    ← Finset.sum_mul]
  ring


lemma emb12_apply (Z : Matrix (ι × κ) (ι × κ) ℂ) (a a' : ι) (x x' : κ) (y y' : κ') :
    emb12 (κ' := κ') Z (a, x, y) (a', x', y') = Z (a, x) (a', x') * if y = y' then 1 else 0 := rfl
lemma emb13_apply (Z : Matrix (ι × κ') (ι × κ') ℂ) (a a' : ι) (x x' : κ) (y y' : κ') :
    emb13 (κ := κ) Z (a, x, y) (a', x', y') = Z (a, y) (a', y') * if x = x' then 1 else 0 := rfl
lemma emb23_apply (h : Matrix (κ × κ') (κ × κ') ℂ) (a a' : ι) (x x' : κ) (y y' : κ') :
    emb23 (ι := ι) h (a, x, y) (a', x', y') = (if a = a' then 1 else 0) * h (x, y) (x', y') := rfl
lemma trMid_apply (M : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) (a a' : ι) (y y' : κ') :
    trMid M (a, y) (a', y') = (Fintype.card κ : ℂ)⁻¹ * ∑ x, M (a, x, y) (a', x, y') := rfl

lemma emb12_mul (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    emb12 (κ' := κ') (M * N) = emb12 M * emb12 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with h
  · subst h; simp
  · simp

lemma emb13_mul (M N : Matrix (ι × κ') (ι × κ') ℂ) :
    emb13 (κ := κ) (M * N) = emb13 M * emb13 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb13_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with h
  · subst h; simp
  · simp

lemma emb23_mul (M N : Matrix (κ × κ') (κ × κ') ℂ) :
    emb23 (ι := ι) (M * N) = emb23 M * emb23 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, one_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

lemma emb12_one : emb12 (κ' := κ') (1 : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb12_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> by_cases h3 : y = y' <;> simp [h1, h2, h3]

lemma emb13_one : emb13 (κ := κ) (1 : Matrix (ι × κ') (ι × κ') ℂ) = 1 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb13_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> by_cases h3 : y = y' <;> simp [h1, h2, h3]

lemma emb23_one : emb23 (ι := ι) (1 : Matrix (κ × κ') (κ × κ') ℂ) = 1 := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [emb23_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : x = x' <;> by_cases h3 : y = y' <;> simp [h1, h2, h3]

lemma trMid_emb13_mul_mul (A B : Matrix (ι × κ') (ι × κ') ℂ)
    (M : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) :
    trMid (emb13 (κ := κ) A * M * emb13 B) = A * trMid M * B := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, Matrix.mul_apply, Fintype.sum_prod_type, emb13_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.mul_sum, Finset.sum_mul]
  -- normalize both sides to sums over x, b, z, b', z'
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma trMid_emb13 [Nonempty κ] (A : Matrix (ι × κ') (ι × κ') ℂ) :
    trMid (emb13 (κ := κ) A) = A := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, emb13_apply, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma trMid_emb12 (A : Matrix (ι × κ) (ι × κ) ℂ) :
    trMid (emb12 (κ' := κ') A) = trR A ⊗ₖ (1 : Matrix κ' κ' ℂ) := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, emb12_apply, kronecker_apply, trR, of_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma trMid_emb23 (h : Matrix (κ × κ') (κ × κ') ℂ) :
    trMid (emb23 (ι := ι) h) = (1 : Matrix ι ι ℂ) ⊗ₖ trL h := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, emb23_apply, kronecker_apply, trL, of_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero]


/-! ### Linearity -/

/-- `trR` as a linear map. -/
def trRL : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := trR
  map_add' M N := by
    ext a a'; simp only [trR_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    ext a a'
    simp only [trR_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

lemma trRL_apply (M : Matrix (ι × κ) (ι × κ) ℂ) : trRL M = trR M := rfl

lemma trR_add (M N : Matrix (ι × κ) (ι × κ) ℂ) : trR (M + N) = trR M + trR N :=
  trRL.map_add M N

lemma trR_sub (M N : Matrix (ι × κ) (ι × κ) ℂ) : trR (M - N) = trR M - trR N :=
  trRL.map_sub M N

lemma trR_smul (c : ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) : trR (c • M) = c • trR M :=
  trRL.map_smul c M

lemma trR_neg (M : Matrix (ι × κ) (ι × κ) ℂ) : trR (-M) = -trR M := trRL.map_neg M

lemma trR_sum {β : Type*} (t : Finset β) (M : β → Matrix (ι × κ) (ι × κ) ℂ) :
    trR (∑ b ∈ t, M b) = ∑ b ∈ t, trR (M b) := map_sum trRL M t

lemma trR_zero : trR (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := trRL.map_zero

/-- `trL` as a linear map. -/
def trLL : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun := trL
  map_add' M N := by
    ext a a'; simp only [trL_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c M := by
    ext a a'
    simp only [trL_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

lemma trL_add (M N : Matrix (ι × κ) (ι × κ) ℂ) : trL (M + N) = trL M + trL N :=
  trLL.map_add M N

lemma trL_sub (M N : Matrix (ι × κ) (ι × κ) ℂ) : trL (M - N) = trL M - trL N :=
  trLL.map_sub M N

lemma trL_smul (c : ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) : trL (c • M) = c • trL M :=
  trLL.map_smul c M

/-! ### `ntr` -/

lemma ntr_mul_comm (M N : Matrix ι ι ℂ) : ntr (M * N) = ntr (N * M) := by
  unfold ntr; rw [trace_mul_comm]

lemma ntr_sub (M N : Matrix ι ι ℂ) : ntr (M - N) = ntr M - ntr N := by
  unfold ntr; rw [trace_sub, mul_sub]

lemma ntr_add (M N : Matrix ι ι ℂ) : ntr (M + N) = ntr M + ntr N := by
  unfold ntr; rw [trace_add, mul_add]

lemma ntr_smul (c : ℂ) (M : Matrix ι ι ℂ) : ntr (c • M) = c * ntr M := by
  unfold ntr; rw [trace_smul, smul_eq_mul]; ring

lemma ntr_sum {β : Type*} (t : Finset β) (M : β → Matrix ι ι ℂ) :
    ntr (∑ b ∈ t, M b) = ∑ b ∈ t, ntr (M b) := by
  unfold ntr; rw [trace_sum, Finset.mul_sum]

lemma ntr_one [Nonempty ι] : ntr (1 : Matrix ι ι ℂ) = 1 := by
  unfold ntr
  rw [trace_one]
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma ntr_eq_zero_of_trace (M : Matrix ι ι ℂ) (h : trace M = 0) : ntr M = 0 := by
  unfold ntr; rw [h, mul_zero]

lemma ntr_comm_zero (M N : Matrix ι ι ℂ) : ntr (M * N - N * M) = 0 := by
  rw [ntr_sub, ntr_mul_comm, sub_self]


/-! ### More on three factors -/

lemma emb12_conjTranspose (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (emb12 (κ' := κ') M)ᴴ = emb12 Mᴴ := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [conjTranspose_apply, emb12_apply]
  by_cases h : y' = y
  · subst h; simp
  · simp [h, Ne.symm h]

lemma emb13_conjTranspose (M : Matrix (ι × κ') (ι × κ') ℂ) :
    (emb13 (κ := κ) M)ᴴ = emb13 Mᴴ := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp only [conjTranspose_apply, emb13_apply]
  by_cases h : x' = x
  · subst h; simp
  · simp [h, Ne.symm h]

lemma emb12_add (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    emb12 (κ' := κ') (M + N) = emb12 M + emb12 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp only [emb12_apply, Matrix.add_apply]; split_ifs <;> simp

lemma emb13_add (M N : Matrix (ι × κ') (ι × κ') ℂ) :
    emb13 (κ := κ) (M + N) = emb13 M + emb13 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp only [emb13_apply, Matrix.add_apply]; split_ifs <;> simp

lemma emb12_smul (c : ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    emb12 (κ' := κ') (c • M) = c • emb12 M := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb12_apply, mul_assoc]

lemma emb13_smul (c : ℂ) (M : Matrix (ι × κ') (ι × κ') ℂ) :
    emb13 (κ := κ) (c • M) = c • emb13 M := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp [emb13_apply, mul_assoc]

lemma emb12_sub (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    emb12 (κ' := κ') (M - N) = emb12 M - emb12 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp only [emb12_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma emb13_sub (M N : Matrix (ι × κ') (ι × κ') ℂ) :
    emb13 (κ := κ) (M - N) = emb13 M - emb13 N := by
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩; simp only [emb13_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma trMid_add (M N : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) :
    trMid (M + N) = trMid M + trMid N := by
  ext ⟨a, y⟩ ⟨a', y'⟩; simp only [trMid_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

lemma trMid_smul (c : ℂ) (M : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) :
    trMid (c • M) = c • trMid M := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  simp only [trMid_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

lemma trMid_sub (M N : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) :
    trMid (M - N) = trMid M - trMid N := by
  ext ⟨a, y⟩ ⟨a', y'⟩; simp only [trMid_apply, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

end Tensor

/-! ### Consequences of the axioms of `LieAlg` and `Rep` -/

section Lie

variable {N : ℕ} (𝔤 : LieAlg N)

namespace LieAlg

lemma f_anti23 (b c e : Fin N) : 𝔤.f b c e = -𝔤.f b e c := by
  have h1 := 𝔤.f_cyc b c e
  have h2 := 𝔤.f_anti c e b
  have h3 := 𝔤.f_cyc b e c
  -- f c e b = f b c e, f e c b = -f c e b, f e c b = f b e c
  linarith

/-- `Σ_{b,c} f_{bcg} f_{bce} = C_adj δ_ge` (sum over the first two indices). -/
lemma casimir12 (g e : Fin N) :
    ∑ b, ∑ c, 𝔤.f b c g * 𝔤.f b c e = if g = e then 𝔤.Cadj else 0 := by
  have h : ∀ b c, 𝔤.f b c g * 𝔤.f b c e = 𝔤.f c g b * 𝔤.f c e b := by
    intro b c; rw [𝔤.f_cyc b c g, 𝔤.f_cyc b c e]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact 𝔤.casimir g e

end LieAlg

namespace Rep

variable {𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Rep 𝔤 ι)

/-- Linear combinations `Σ_e v_e T^e` with complex coefficients. -/
def lc : (Fin N → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := ∑ e, v e • A.T e
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]

lemma lc_apply (v : Fin N → ℂ) : A.lc v = ∑ e, v e • A.T e := rfl

lemma lc_single (g : Fin N) (z : ℂ) : A.lc (fun e => if g = e then z else 0) = z • A.T g := by
  rw [lc_apply, Finset.sum_eq_single g]
  · simp
  · intro e _ he; simp [Ne.symm he]
  · simp

lemma act_eq_lc (y : Fin N → ℝ) : A.act y = A.lc (fun e => (y e : ℂ)) := rfl

lemma comm_eq_lc (b c : Fin N) :
    A.T b * A.T c - A.T c * A.T b = A.lc (fun e => Complex.I * 𝔤.f b c e) := by
  rw [A.comm, lc_apply, Finset.smul_sum]
  simp only [smul_smul]

/-- `[T^b, Σ_e v_e T^e] = Σ_g (i Σ_e v_e f_{beg}) T^g`. -/
lemma comm_lc (b : Fin N) (v : Fin N → ℂ) :
    A.T b * A.lc v - A.lc v * A.T b
      = A.lc (fun g => Complex.I * ∑ e, v e * 𝔤.f b e g) := by
  have h1 : A.T b * A.lc v - A.lc v * A.T b = ∑ e, v e • (A.T b * A.T e - A.T e * A.T b) := by
    rw [lc_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have h2 : (fun g => Complex.I * ∑ e, v e * (𝔤.f b e g : ℂ))
      = ∑ e, v e • (fun g => Complex.I * (𝔤.f b e g : ℂ)) := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; ring
  rw [h1, h2, map_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [map_smul, comm_eq_lc]

lemma act_add (y z : Fin N → ℝ) : A.act (y + z) = A.act y + A.act z := by
  unfold act; simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

lemma act_smul (r : ℝ) (y : Fin N → ℝ) : A.act (r • y) = (r : ℂ) • A.act y := by
  unfold act
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

lemma act_zero : A.act 0 = 0 := by unfold act; simp

lemma act_herm (y : Fin N → ℝ) : (A.act y)ᴴ = A.act y := by
  unfold act
  rw [conjTranspose_sum]
  simp only [conjTranspose_smul, A.herm, Complex.star_def, Complex.conj_ofReal]

/-- `Σ_{b,c} f_{bcg} [T^b, T^c] = i C_adj T^g`. -/
lemma sum_f_comm (g : Fin N) :
    ∑ b, ∑ c, (𝔤.f b c g : ℂ) • (A.T b * A.T c - A.T c * A.T b)
      = (Complex.I * 𝔤.Cadj) • A.T g := by
  simp_rw [comm_eq_lc, ← map_smul, ← map_sum]
  rw [← lc_single]
  congr 1
  funext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h := 𝔤.casimir12 g e
  have h' : ∑ b, ∑ c, (𝔤.f b c g : ℂ) * (Complex.I * 𝔤.f b c e)
      = Complex.I * ((∑ b, ∑ c, 𝔤.f b c g * 𝔤.f b c e : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [h', h]
  split_ifs <;> simp

/-- The represented generators are traceless. -/
lemma trace_T (g : Fin N) : trace (A.T g) = 0 := by
  have h := congrArg trace (A.sum_f_comm g)
  rw [trace_smul, trace_sum] at h
  simp_rw [trace_sum, trace_smul, trace_sub, trace_mul_comm (A.T _) (A.T _), sub_self,
    smul_zero, Finset.sum_const_zero] at h
  have hne : Complex.I * (𝔤.Cadj : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast 𝔤.Cadj_pos.ne')
  exact (smul_eq_zero.mp h.symm).resolve_left hne

lemma ntr_T (g : Fin N) : ntr (A.T g) = 0 := ntr_eq_zero_of_trace _ (A.trace_T g)

lemma trace_lc (v : Fin N → ℂ) : trace (A.lc v) = 0 := by
  rw [lc_apply, trace_sum]; simp [trace_smul, A.trace_T]

lemma trace_act (y : Fin N → ℝ) : trace (A.act y) = 0 := A.trace_lc _

lemma ntr_act (y : Fin N → ℝ) : ntr (A.act y) = 0 := ntr_eq_zero_of_trace _ (A.trace_act y)

lemma cas_add (M M' : Matrix ι ι ℂ) : A.cas (M + M') = A.cas M + A.cas M' := by
  unfold cas
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  noncomm_ring

lemma cas_smul (z : ℂ) (M : Matrix ι ι ℂ) : A.cas (z • M) = z • A.cas M := by
  unfold cas
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

/-- The Casimir as a linear map. -/
def casL : Module.End ℂ (Matrix ι ι ℂ) where
  toFun := A.cas
  map_add' := A.cas_add
  map_smul' := A.cas_smul

lemma casL_apply (M : Matrix ι ι ℂ) : A.casL M = A.cas M := rfl

/-- `Σ_b [T^b, [T^b, T^c]] = C_adj T^c`. -/
lemma cas_T (c : Fin N) : A.cas (A.T c) = (𝔤.Cadj : ℂ) • A.T c := by
  unfold cas
  simp_rw [comm_eq_lc, comm_lc, ← map_sum]
  rw [← lc_single]
  congr 1
  funext g
  simp only [Finset.sum_apply]
  have h := 𝔤.casimir c g
  have h' : ∑ b, Complex.I * ∑ e, Complex.I * (𝔤.f b c e : ℂ) * 𝔤.f b e g
      = ((∑ b, ∑ e, 𝔤.f b c e * 𝔤.f b g e : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [𝔤.f_anti23 b e g]
    push_cast
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(𝔤.f b c e : ℂ) * (𝔤.f b g e : ℂ)) * this
  rw [h', h]
  split_ifs <;> simp

lemma cas_lc (v : Fin N → ℂ) : A.cas (A.lc v) = (𝔤.Cadj : ℂ) • A.lc v := by
  rw [lc_apply]
  rw [show A.cas (∑ e, v e • A.T e) = A.casL (∑ e, v e • A.T e) from rfl, map_sum]
  simp_rw [map_smul, casL_apply, A.cas_T, smul_comm (v _) (𝔤.Cadj : ℂ), ← Finset.smul_sum]

lemma cas_act (y : Fin N → ℝ) : A.cas (A.act y) = (𝔤.Cadj : ℂ) • A.act y := A.cas_lc _

/-- `[T^b, π(y)] = i π(ad_b y)` with `(ad_b y)_e = Σ_c f_{bce} y_c`. -/
lemma comm_act (b : Fin N) (y : Fin N → ℝ) :
    A.T b * A.act y - A.act y * A.T b
      = Complex.I • A.act (fun e => ∑ c, 𝔤.f b c e * y c) := by
  rw [act_eq_lc, comm_lc, act_eq_lc, ← map_smul]
  congr 1
  funext g
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  apply Finset.sum_congr rfl; intro c _; ring

/-- `τ(T^b T^b) = c ≥ 0`. -/
lemma cT_nonneg [Nonempty ι] (b : Fin N) : 0 ≤ A.cT := by
  have h := A.trace_orth b b
  simp only [ite_true] at h
  have hpos : 0 ≤ (trace ((A.T b)ᴴ * A.T b)).re := by
    rw [trace, Complex.re_sum]
    apply Finset.sum_nonneg; intro i _
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_nonneg; intro j _
    rw [show (star (A.T b j i) * A.T b j i).re = Complex.normSq (A.T b j i) by
      rw [Complex.normSq_apply]; simp [Complex.mul_re]]
    exact Complex.normSq_nonneg _
  rw [A.herm] at hpos
  have : (A.cT : ℂ).re = ((Fintype.card ι : ℂ)⁻¹ * trace (A.T b * A.T b)).re := by
    rw [← h]; rfl
  rw [Complex.ofReal_re] at this
  rw [this]
  have hc : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  positivity

end Rep

end Lie

end Kpz.LaxFamily
