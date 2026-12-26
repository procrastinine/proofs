import Kpz.EasyAxis.Blocks
import Kpz.LaxFamily.Chain

/-!
# The Lax operator of the easy-axis XXZ chain

The bond is `h = σ^x⊗σ^x + σ^y⊗σ^y + Δ σ^z⊗σ^z` with `Δ = cosh η`. For an auxiliary space with
`s+1` states, `m = k - s/2` for `k = 0, …, s`, the `q`-deformed Lax operator is

`L(λ) = sinh(λ + ηS^z) ⊗ e_{↑↑} + sinh(λ - ηS^z) ⊗ e_{↓↓} + S^- ⊗ e_{↑↓} + S^+ ⊗ e_{↓↑}`,

where `S^+` has the entries `(sinh(η(k+1)) sinh(η(s-k)))^{1/2}` from `k` to `k+1`; this absorbs the
factor `sinh η` of the usual normalization.

* `sutherland`: `[h_{12}, L_2 L_1] = 2 sinh η (L_2 L_1' - L_2' L_1)`.
* `gate`: on the line `λ = η/2 + iθ` the operator `R = W^{-1/2} L`, `W = sinh²(η(s+1)/2) + sin²θ`,
  is unitary.
* `drift`: the gate satisfies `DriftGate` with the constant `2 sinh η`, so its rows commute with
  the dynamics of the chain.
-/

noncomputable section

open Matrix Finset Kpz.Lax
open scoped Kronecker ComplexConjugate

namespace Kpz.EasyAxis

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Setting

/-! ### The bond -/

/-- The bond `2(σ⁺⊗σ⁻ + σ⁻⊗σ⁺) + cosh η σ^z⊗σ^z`. -/
def bondM (η : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 : ℂ) • (!![0, 1; 0, 0] ⊗ₖ !![0, 0; 1, 0] + !![0, 0; 1, 0] ⊗ₖ !![0, 1; 0, 0])
    + ((Real.cosh η : ℝ) : ℂ) • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1])

lemma bondM_conjTranspose (η : ℝ) : (bondM η)ᴴ = bondM η := by
  ext ⟨a, c⟩ ⟨b, e⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases e <;>
    simp [bondM, ← Complex.cosh_conj]

/-- The XXZ chain with anisotropy `cosh η`. -/
def bond (η : ℝ) : Bond 2 :=
  Bond.ofHerm (toCfg (bondM η)) (by rw [toCfg_conjTranspose, bondM_conjTranspose])

/-- The charge `σ^z/2`. -/
def charge : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -(1 / 2)]

/-! ### Amplitudes -/

section Scalars

variable (η : ℝ) (s : ℕ)

/-- `sinh(η(k+1)) sinh(η(s-k))`, the square of the matrix element of `S^+` from `k` to `k+1`. -/
def up (k : ℕ) : ℝ := Real.sinh (η * (k + 1)) * Real.sinh (η * (s - k))

/-- `sinh(ηk) sinh(η(s+1-k))`, the square of the matrix element of `S^-` from `k` to `k-1`. -/
def down (k : ℕ) : ℝ := Real.sinh (η * k) * Real.sinh (η * (s + 1 - k))

/-- The matrix element of `S^+` from `k` to `k+1`. -/
def amp (k : ℕ) : ℝ := Real.sqrt (up η s k)

lemma up_top : up η s s = 0 := by simp [up]
lemma down_zero : down η s 0 = 0 := by simp [down]
lemma down_succ (k : ℕ) : down η s (k + 1) = up η s k := by
  unfold down up; push_cast; congr 2; ring

variable {η}

lemma up_nonneg (hη : 0 ≤ η) {k : ℕ} (hk : k ≤ s) : 0 ≤ up η s k := by
  have : (k : ℝ) ≤ s := by exact_mod_cast hk
  exact mul_nonneg (Real.sinh_nonneg_iff.2 (by positivity))
    (Real.sinh_nonneg_iff.2 (mul_nonneg hη (by linarith)))

lemma amp_sq (hη : 0 ≤ η) {k : ℕ} (hk : k ≤ s) : amp η s k ^ 2 = up η s k :=
  Real.sq_sqrt (up_nonneg s hη hk)

variable (η)

/-- `w_s = sinh(η(s+1)/2)`. -/
def width : ℝ := Real.sinh (η * (s + 1) / 2)

lemma up_eq (k : ℕ) : up η s k = width η s ^ 2 - Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 := by
  unfold up width
  rw [show η * ((k : ℝ) + 1) = η * (s + 1) / 2 + η * (k - s / 2 + 1 / 2) by ring,
    show η * ((s : ℝ) - k) = η * (s + 1) / 2 - η * (k - s / 2 + 1 / 2) by ring,
    Real.sinh_add, Real.sinh_sub]
  have h1 := Real.cosh_sq (η * (s + 1) / 2)
  have h2 := Real.cosh_sq (η * (k - s / 2 + 1 / 2))
  linear_combination Real.sinh (η * (s + 1) / 2) ^ 2 * h2
    - Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 * h1

lemma down_eq (k : ℕ) : down η s k = width η s ^ 2 - Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2 := by
  unfold down width
  rw [show η * (k : ℝ) = η * (s + 1) / 2 + η * (k - s / 2 - 1 / 2) by ring,
    show η * ((s : ℝ) + 1 - k) = η * (s + 1) / 2 - η * (k - s / 2 - 1 / 2) by ring,
    Real.sinh_add, Real.sinh_sub]
  have h1 := Real.cosh_sq (η * (s + 1) / 2)
  have h2 := Real.cosh_sq (η * (k - s / 2 - 1 / 2))
  linear_combination Real.sinh (η * (s + 1) / 2) ^ 2 * h2
    - Real.sinh (η * (k - s / 2 - 1 / 2)) ^ 2 * h1

/-- `S^-S^+ - S^+S^- = -sinh η sinh(2ηS^z)`. -/
lemma up_sub_down (k : ℕ) :
    up η s k - down η s k = -(Real.sinh η * Real.sinh (2 * (η * (k - s / 2)))) := by
  rw [up_eq, down_eq, show η * ((k : ℝ) - s / 2 + 1 / 2) = η * (k - s / 2) + η / 2 by ring,
    show η * ((k : ℝ) - s / 2 - 1 / 2) = η * (k - s / 2) - η / 2 by ring,
    show Real.sinh η = 2 * Real.sinh (η / 2) * Real.cosh (η / 2) by
      rw [← Real.sinh_two_mul]; congr 1; ring, Real.sinh_two_mul, Real.sinh_add, Real.sinh_sub]
  ring

/-- The diagonal entries `sinh(λ ± ηm)` and `cosh(λ ± ηm)`; `σ = ±1` is the sign. -/
def shEntry (σ : ℝ) (lam : ℂ) (k : ℕ) : ℂ := Complex.sinh (lam + σ * η * (k - s / 2))
def chEntry (σ : ℝ) (lam : ℂ) (k : ℕ) : ℂ := Complex.cosh (lam + σ * η * (k - s / 2))

lemma shEntry_succ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (lam : ℂ) (k : ℕ) :
    shEntry η s σ lam (k + 1) = shEntry η s σ lam k * Complex.cosh η
      + σ * chEntry η s σ lam k * Complex.sinh η := by
  unfold shEntry chEntry
  rw [show lam + σ * η * (((k + 1 : ℕ) : ℂ) - s / 2) = lam + σ * η * (k - s / 2) + σ * η by
    push_cast; ring, Complex.sinh_add]
  rcases hσ with rfl | rfl <;> simp [Complex.sinh_neg, Complex.cosh_neg]

lemma chEntry_succ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (lam : ℂ) (k : ℕ) :
    chEntry η s σ lam (k + 1) = chEntry η s σ lam k * Complex.cosh η
      + σ * shEntry η s σ lam k * Complex.sinh η := by
  unfold shEntry chEntry
  rw [show lam + σ * η * (((k + 1 : ℕ) : ℂ) - s / 2) = lam + σ * η * (k - s / 2) + σ * η by
    push_cast; ring, Complex.cosh_add]
  rcases hσ with rfl | rfl <;> simp [Complex.sinh_neg, Complex.cosh_neg]

end Scalars

/-! ### The Lax operator and the relation with the bond -/

variable (η : ℝ) (s : ℕ) (lam : ℂ)

/-- The Lax operator `L(λ)`. -/
def laxOp : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ :=
  blk (dia s (shEntry η s 1 lam)) (lower s (amp η s)) (raise s (amp η s))
    (dia s (shEntry η s (-1) lam))

/-- The derivative `L'(λ)`. -/
def laxDeriv : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ :=
  blk (dia s (chEntry η s 1 lam)) 0 0 (dia s (chEntry η s (-1) lam))

/-- An identity between the products of diagonal matrices with `S^-`, from its entries. -/
lemma lower_identity {r : ℕ → ℝ} {f g f' g' : ℕ → ℂ} {a b c c' : ℂ}
    (h : ∀ k, a * f (k + 1) + b * g k = c * f' (k + 1) + c' * g' k) :
    a • (lower s r * dia s f) + b • (dia s g * lower s r)
      = c • (lower s r * dia s f') + c' • (dia s g' * lower s r) := by
  ext i j
  simp only [dia, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    lower, smul_eq_mul]
  by_cases hij : (j : ℕ) = i + 1
  · simp only [hij, if_true]
    linear_combination (r i : ℂ) * h i
  · simp [hij]

/-- An identity between the products of diagonal matrices with `S^+`, from its entries. -/
lemma raise_identity {r : ℕ → ℝ} {f g f' g' : ℕ → ℂ} {a b c c' : ℂ}
    (h : ∀ k, a * f k + b * g (k + 1) = c * f' k + c' * g' (k + 1)) :
    a • (raise s r * dia s f) + b • (dia s g * raise s r)
      = c • (raise s r * dia s f') + c' • (dia s g' * raise s r) := by
  ext i j
  simp only [dia, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    raise, smul_eq_mul]
  by_cases hij : (i : ℕ) = j + 1
  · simp only [hij, if_true]
    linear_combination (r j : ℂ) * h j
  · simp [hij]

variable {η}

/-- **The relation between the Lax operator and the bond** (xxz:lem:lax (iv)). -/
theorem sutherland (hη : 0 ≤ η) :
    emb23 (bondM η) * (emb13 (laxOp η s lam) * emb12 (laxOp η s lam))
        - emb13 (laxOp η s lam) * emb12 (laxOp η s lam) * emb23 (bondM η)
      = ((2 * Real.sinh η : ℝ) : ℂ) • (emb13 (laxOp η s lam) * emb12 (laxDeriv η s lam)
        - emb13 (laxDeriv η s lam) * emb12 (laxOp η s lam)) := by
  have hcs := Complex.cosh_sq (η : ℂ)
  have hup := shEntry_succ η s 1 (Or.inl rfl) lam
  have hum := shEntry_succ η s (-1) (Or.inr rfl) lam
  have hcp := chEntry_succ η s 1 (Or.inl rfl) lam
  have hcm := chEntry_succ η s (-1) (Or.inr rfl) lam
  have hdiag : ∀ f g : ℕ → ℂ, dia s f * dia s g = dia s g * dia s f := fun f g => by
    rw [dia_mul, dia_mul]; exact dia_congr fun k _ => mul_comm _ _
  have hlr := lower_raise (s := s) (r := amp η s) (u := up η s) (fun k hk => amp_sq s hη hk)
    (up_top η s)
  have hrl := raise_lower (s := s) (r := amp η s) (u' := down η s) (down_zero η s)
    (fun k hk => by rw [down_succ, amp_sq s hη hk.le])
  have hmid : (2 : ℂ) • (lower s (amp η s) * raise s (amp η s))
      - (2 : ℂ) • (raise s (amp η s) * lower s (amp η s))
      = ((2 * Real.sinh η : ℝ) : ℂ) • (dia s (shEntry η s (-1) lam) * dia s (chEntry η s 1 lam)
        - dia s (chEntry η s (-1) lam) * dia s (shEntry η s 1 lam)) := by
    rw [hlr, hrl, dia_smul, dia_smul, dia_sub, dia_mul, dia_mul, dia_sub, dia_smul]
    refine dia_congr fun k _ => ?_
    have h1 : ((up η s k : ℝ) : ℂ) - ((down η s k : ℝ) : ℂ)
        = -(Complex.sinh η * Complex.sinh (2 * (η * (k - s / 2)))) := by
      rw [← Complex.ofReal_sub, up_sub_down]; push_cast; ring_nf
    have h2 : shEntry η s (-1) lam k * chEntry η s 1 lam k
        - chEntry η s (-1) lam k * shEntry η s 1 lam k
        = -Complex.sinh (2 * (η * (k - s / 2))) := by
      unfold shEntry chEntry
      rw [← Complex.sinh_neg, ← Complex.sinh_sub]; congr 1; push_cast; ring
    rw [h2]; push_cast
    linear_combination 2 * h1
  refine commutator_of_entries fun a c b e => ?_
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases e <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bondM, laxOp, laxDeriv, Fin.zero_eta,
      Fin.mk_one, ent_blk₀₀, ent_blk₀₁, ent_blk₁₀, ent_blk₁₁, Matrix.add_apply, Matrix.smul_apply,
      kronecker_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero,
      zero_add, mul_neg, neg_mul, neg_neg, neg_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, zero_sub]
  · rw [hdiag (chEntry η s 1 lam)]; module
  · have h := lower_identity (s := s) (r := amp η s) (f := shEntry η s 1 lam)
      (g := shEntry η s 1 lam) (f' := chEntry η s 1 lam) (g' := chEntry η s 1 lam)
      (a := 2 * ((Real.cosh η : ℝ) : ℂ)) (b := -2) (c := ((2 * Real.sinh η : ℝ) : ℂ)) (c' := 0)
      (fun k => by
        rw [hup, hcp]; push_cast
        linear_combination 2 * shEntry η s 1 lam k * hcs)
    linear_combination (norm := module) h
  · have h := lower_identity (s := s) (r := amp η s) (f := shEntry η s 1 lam)
      (g := shEntry η s 1 lam) (f' := chEntry η s 1 lam) (g' := chEntry η s 1 lam)
      (a := -2) (b := 2 * ((Real.cosh η : ℝ) : ℂ)) (c := 0) (c' := -((2 * Real.sinh η : ℝ) : ℂ))
      (fun k => by
        rw [hup, hcp]; push_cast
        linear_combination 0)
    linear_combination (norm := module) h
  · module
  · have h := raise_identity (s := s) (r := amp η s) (f := shEntry η s 1 lam)
      (g := shEntry η s 1 lam) (f' := chEntry η s 1 lam) (g' := chEntry η s 1 lam)
      (a := -(2 * ((Real.cosh η : ℝ) : ℂ))) (b := 2) (c := ((2 * Real.sinh η : ℝ) : ℂ)) (c' := 0)
      (fun k => by
        rw [hup, hcp]; push_cast
        linear_combination 0)
    linear_combination (norm := module) h
  · linear_combination (norm := module) hmid
  · rw [hdiag (shEntry η s 1 lam)]; module
  · have h := lower_identity (s := s) (r := amp η s) (f := shEntry η s (-1) lam)
      (g := shEntry η s (-1) lam) (f' := chEntry η s (-1) lam) (g' := chEntry η s (-1) lam)
      (a := 2) (b := -(2 * ((Real.cosh η : ℝ) : ℂ))) (c := 0) (c' := -((2 * Real.sinh η : ℝ) : ℂ))
      (fun k => by
        rw [hum, hcm]; push_cast
        linear_combination 0)
    linear_combination (norm := module) h
  · have h := raise_identity (s := s) (r := amp η s) (f := shEntry η s 1 lam)
      (g := shEntry η s 1 lam) (f' := chEntry η s 1 lam) (g' := chEntry η s 1 lam)
      (a := 2) (b := -(2 * ((Real.cosh η : ℝ) : ℂ))) (c := 0) (c' := -((2 * Real.sinh η : ℝ) : ℂ))
      (fun k => by
        rw [hup, hcp]; push_cast
        linear_combination -(2 * shEntry η s 1 lam k) * hcs)
    linear_combination (norm := module) h
  · rw [hdiag (shEntry η s 1 lam)]; module
  · rw [hdiag (shEntry η s 1 lam) (chEntry η s (-1) lam), hdiag (chEntry η s 1 lam)]
    linear_combination (norm := module) -hmid
  · have h := lower_identity (s := s) (r := amp η s) (f := shEntry η s (-1) lam)
      (g := shEntry η s (-1) lam) (f' := chEntry η s (-1) lam) (g' := chEntry η s (-1) lam)
      (a := -(2 * ((Real.cosh η : ℝ) : ℂ))) (b := 2) (c := ((2 * Real.sinh η : ℝ) : ℂ)) (c' := 0)
      (fun k => by
        rw [hum, hcm]; push_cast
        linear_combination -(2 * shEntry η s (-1) lam k) * hcs)
    linear_combination (norm := module) h
  · module
  · have h := raise_identity (s := s) (r := amp η s) (f := shEntry η s (-1) lam)
      (g := shEntry η s (-1) lam) (f' := chEntry η s (-1) lam) (g' := chEntry η s (-1) lam)
      (a := -2) (b := 2 * ((Real.cosh η : ℝ) : ℂ)) (c := 0) (c' := -((2 * Real.sinh η : ℝ) : ℂ))
      (fun k => by
        rw [hum, hcm]; push_cast
        linear_combination 2 * shEntry η s (-1) lam k * hcs)
    linear_combination (norm := module) h
  · have h := raise_identity (s := s) (r := amp η s) (f := shEntry η s (-1) lam)
      (g := shEntry η s (-1) lam) (f' := chEntry η s (-1) lam) (g' := chEntry η s (-1) lam)
      (a := 2 * ((Real.cosh η : ℝ) : ℂ)) (b := -2) (c := ((2 * Real.sinh η : ℝ) : ℂ)) (c' := 0)
      (fun k => by
        rw [hum, hcm]; push_cast
        linear_combination 0)
    linear_combination (norm := module) h
  · rw [hdiag (chEntry η s (-1) lam)]; module

/-! ### Symmetries -/

/-- The exchange of the states `k` and `s-k`, and of `↑` and `↓`. -/
def flipIndex (s : ℕ) : Equiv.Perm (Fin (s + 1) × Fin 2) := Fin.revPerm.prodCongr Fin.revPerm

lemma up_rev {k : ℕ} (hk : k < s) : up η s (s - (k + 1)) = up η s k := by
  unfold up
  rw [Nat.cast_sub hk, mul_comm]
  push_cast
  congr 2 <;> ring

lemma shEntry_rev (σ : ℝ) {k : ℕ} (hk : k ≤ s) :
    shEntry η s σ lam (s - k) = shEntry η s (-σ) lam k := by
  unfold shEntry
  rw [Nat.cast_sub hk]; congr 1; push_cast; ring

lemma chEntry_rev (σ : ℝ) {k : ℕ} (hk : k ≤ s) :
    chEntry η s σ lam (s - k) = chEntry η s (-σ) lam k := by
  unfold chEntry
  rw [Nat.cast_sub hk]; congr 1; push_cast; ring

lemma dia_rev {f g : ℕ → ℂ} (h : ∀ k ≤ s, f (s - k) = g k) (i j : Fin (s + 1)) :
    dia s f i.rev j.rev = dia s g i j := by
  unfold dia
  simp only [Matrix.diagonal_apply, Fin.rev_inj]
  split_ifs
  · rw [Fin.val_rev, ← h i (by omega)]; congr 1; omega
  · rfl

lemma raise_rev (i j : Fin (s + 1)) :
    raise s (amp η s) i.rev j.rev = lower s (amp η s) i j := by
  unfold raise lower amp
  simp only [Fin.val_rev]
  by_cases h : (j : ℕ) = i + 1
  · rw [ite_eq_left (by omega), ite_eq_left h,
      show s + 1 - ((j : ℕ) + 1) = s - ((i : ℕ) + 1) by omega, up_rev s (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h]

lemma lower_rev (i j : Fin (s + 1)) :
    lower s (amp η s) i.rev j.rev = raise s (amp η s) i j := by
  rw [← raise_rev, Fin.rev_rev, Fin.rev_rev]

/-- `L(λ)` is invariant under the exchange of the two spin directions (xxz:lem:lax (iii)). -/
theorem laxOp_flip : (laxOp η s lam).submatrix (flipIndex s) (flipIndex s) = laxOp η s lam := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b
  · exact dia_rev s (fun k hk => by rw [shEntry_rev s lam _ hk, neg_neg]) i j
  · exact raise_rev s i j
  · exact lower_rev s i j
  · exact dia_rev s (fun k hk => shEntry_rev s lam _ hk) i j

/-- `L'(λ)` is invariant under the exchange of the two spin directions (xxz:lem:lax (iii)). -/
theorem laxDeriv_flip :
    (laxDeriv η s lam).submatrix (flipIndex s) (flipIndex s) = laxDeriv η s lam := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b
  · exact dia_rev s (fun k hk => by rw [chEntry_rev s lam _ hk, neg_neg]) i j
  · rfl
  · rfl
  · exact dia_rev s (fun k hk => chEntry_rev s lam _ hk) i j

/-- The value `m = k - s/2` of `S^z` in the state `k`. -/
def pos (s : ℕ) (k : ℕ) : ℝ := k - s / 2

/-- The sum `S^z ⊗ 1 + 1 ⊗ σ^z/2`. -/
def total (s : ℕ) : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ :=
  auxHom (Fin (s + 1)) (Fin 2) (dia s fun k => (pos s k : ℂ))
    + siteHom (Fin (s + 1)) (Fin 2) charge

lemma total_eq : total s
    = blk (dia s fun k => (pos s k : ℂ) + 1 / 2) 0 0 (dia s fun k => (pos s k : ℂ) - 1 / 2) := by
  unfold total charge
  rw [blk_aux, blk_site, blk_add, dia_one, dia_smul, dia_smul, dia_add, dia_add, add_zero]
  congr 1 <;> refine dia_congr fun k _ => by ring

/-- `L(λ)` commutes with `S^z ⊗ 1 + 1 ⊗ σ^z/2` (xxz:lem:lax (iii)). -/
theorem laxOp_comm : Commute (laxOp η s lam) (total s) := by
  rw [total_eq]
  unfold laxOp Commute SemiconjBy
  rw [blk_mul, blk_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [dia_mul, dia_mul]; exact dia_congr fun k _ => mul_comm _ _
  · rw [lower_dia]; congr 1; refine dia_congr fun k _ => ?_
    unfold pos; push_cast; ring
  · rw [dia_raise]; congr 1; refine dia_congr fun k _ => ?_
    unfold pos; push_cast; ring
  · rw [dia_mul, dia_mul]; exact dia_congr fun k _ => mul_comm _ _

/-- `L'(λ)` commutes with `S^z ⊗ 1 + 1 ⊗ σ^z/2` (xxz:lem:lax (iii)). -/
theorem laxDeriv_comm : Commute (laxDeriv η s lam) (total s) := by
  rw [total_eq]
  unfold laxDeriv Commute SemiconjBy
  rw [blk_mul, blk_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, dia_mul]
  congr 1 <;> exact dia_congr fun k _ => mul_comm _ _

/-! ### Unitarity -/

lemma sinh_mul_sinh (a b : ℂ) :
    Complex.sinh a * Complex.sinh b
      = Complex.sinh ((a + b) / 2) ^ 2 - Complex.sinh ((a - b) / 2) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (a - b) / 2 := ⟨_, rfl⟩
  rw [← hu, ← hv, show a = u + v by rw [hu, hv]; ring, show b = u - v by rw [hu, hv]; ring,
    Complex.sinh_add, Complex.sinh_sub]
  linear_combination Complex.sinh u ^ 2 * Complex.cosh_sq v
    - Complex.sinh v ^ 2 * Complex.cosh_sq u

/-- `L(λ) L(η-λ) = (w_s² - sinh²(λ - η/2)) 1` (xxz:lem:lax (i)). -/
theorem laxOp_mul (hη : 0 ≤ η) :
    laxOp η s lam * laxOp η s (η - lam)
      = (((width η s ^ 2 : ℝ) : ℂ) - Complex.sinh (lam - η / 2) ^ 2) • 1 := by
  have hlr := lower_raise (s := s) (r := amp η s) (u := up η s) (fun k hk => amp_sq s hη hk)
    (up_top η s)
  have hrl := raise_lower (s := s) (r := amp η s) (u' := down η s) (down_zero η s)
    (fun k hk => by rw [down_succ, amp_sq s hη hk.le])
  unfold laxOp
  rw [blk_mul, blk_one, blk_smul]
  congr 1
  · rw [hlr, dia_mul, dia_add, dia_one, dia_smul]
    refine dia_congr fun k _ => ?_
    unfold shEntry
    rw [sinh_mul_sinh, up_eq,
      show (lam + ((1 : ℝ) : ℂ) * η * (k - s / 2) + (η - lam + ((1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
        = η * (k - s / 2 + 1 / 2) by push_cast; ring,
      show (lam + ((1 : ℝ) : ℂ) * η * (k - s / 2) - (η - lam + ((1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
        = lam - η / 2 by ring]
    push_cast; ring
  · have h := lower_identity (s := s) (r := amp η s) (f := shEntry η s (-1) (η - lam))
      (g := shEntry η s 1 lam) (f' := 0) (g' := 0) (a := 1) (b := 1) (c := 0) (c' := 0)
      (fun k => by
        simp only [zero_mul, add_zero, one_mul]
        unfold shEntry
        rw [show (η : ℂ) - lam + ((-1 : ℝ) : ℂ) * η * (((k + 1 : ℕ) : ℂ) - s / 2)
          = -(lam + ((1 : ℝ) : ℂ) * η * (k - s / 2)) by push_cast; ring, Complex.sinh_neg]
        ring)
    linear_combination (norm := module) h
  · have h := raise_identity (s := s) (r := amp η s) (f := shEntry η s 1 (η - lam))
      (g := shEntry η s (-1) lam) (f' := 0) (g' := 0) (a := 1) (b := 1) (c := 0) (c' := 0)
      (fun k => by
        simp only [zero_mul, add_zero, one_mul]
        unfold shEntry
        rw [show (η : ℂ) - lam + ((1 : ℝ) : ℂ) * η * (k - s / 2)
          = -(lam + ((-1 : ℝ) : ℂ) * η * (((k + 1 : ℕ) : ℂ) - s / 2)) by push_cast; ring,
          Complex.sinh_neg]
        ring)
    linear_combination (norm := module) h
  · rw [hrl, dia_mul, dia_add, dia_one, dia_smul]
    refine dia_congr fun k _ => ?_
    unfold shEntry
    rw [sinh_mul_sinh, down_eq,
      show (lam + ((-1 : ℝ) : ℂ) * η * (k - s / 2) + (η - lam + ((-1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
        = -(η * (k - s / 2 - 1 / 2)) by push_cast; ring,
      show (lam + ((-1 : ℝ) : ℂ) * η * (k - s / 2) - (η - lam + ((-1 : ℝ) : ℂ) * η * (k - s / 2))) / 2
        = lam - η / 2 by ring, Complex.sinh_neg]
    push_cast; ring

/-- `L(η-λ) L'(λ) - L'(η-λ) L(λ) = sinh(η-2λ) 1`. -/
theorem laxOp_deriv :
    laxOp η s (η - lam) * laxDeriv η s lam - laxDeriv η s (η - lam) * laxOp η s lam
      = Complex.sinh (η - 2 * lam) • 1 := by
  unfold laxOp laxDeriv
  rw [blk_mul, blk_mul, sub_eq_add_neg, blk_neg, blk_add, blk_one, blk_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [← sub_eq_add_neg, dia_mul, dia_mul, dia_sub, dia_one, dia_smul]
    refine dia_congr fun k _ => ?_
    unfold shEntry chEntry
    rw [← Complex.sinh_sub, mul_one]; congr 1; ring
  · have h := lower_identity (s := s) (r := amp η s) (f := chEntry η s (-1) lam)
      (g := chEntry η s 1 (η - lam)) (f' := 0) (g' := 0) (a := 1) (b := -1) (c := 0) (c' := 0)
      (fun k => by
        simp only [zero_mul, add_zero, one_mul]
        unfold chEntry
        rw [show lam + ((-1 : ℝ) : ℂ) * η * (((k + 1 : ℕ) : ℂ) - s / 2)
          = -(η - lam + ((1 : ℝ) : ℂ) * η * (k - s / 2)) by push_cast; ring, Complex.cosh_neg]
        ring)
    linear_combination (norm := module) h
  · have h := raise_identity (s := s) (r := amp η s) (f := chEntry η s 1 lam)
      (g := chEntry η s (-1) (η - lam)) (f' := 0) (g' := 0) (a := 1) (b := -1) (c := 0) (c' := 0)
      (fun k => by
        simp only [zero_mul, add_zero, one_mul]
        unfold chEntry
        rw [show lam + ((1 : ℝ) : ℂ) * η * (k - s / 2)
          = -(η - lam + ((-1 : ℝ) : ℂ) * η * (((k + 1 : ℕ) : ℂ) - s / 2)) by push_cast; ring,
          Complex.cosh_neg]
        ring)
    linear_combination (norm := module) h
  · rw [← sub_eq_add_neg, dia_mul, dia_mul, dia_sub, dia_one, dia_smul]
    refine dia_congr fun k _ => ?_
    unfold shEntry chEntry
    rw [← Complex.sinh_sub, mul_one]; congr 1; ring

lemma conj_shEntry (σ : ℝ) (k : ℕ) : conj (shEntry η s σ lam k) = shEntry η s σ (conj lam) k := by
  unfold shEntry
  rw [← Complex.sinh_conj]
  congr 1
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_natCast, map_ofNat]

lemma conj_chEntry (σ : ℝ) (k : ℕ) : conj (chEntry η s σ lam k) = chEntry η s σ (conj lam) k := by
  unfold chEntry
  rw [← Complex.cosh_conj]
  congr 1
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_natCast, map_ofNat]

lemma laxOp_conjTranspose : (laxOp η s lam)ᴴ = laxOp η s (conj lam) := by
  unfold laxOp
  rw [blk_conjTranspose, dia_conjTranspose, dia_conjTranspose, raise_conjTranspose,
    lower_conjTranspose]
  simp only [conj_shEntry]

lemma laxDeriv_conjTranspose : (laxDeriv η s lam)ᴴ = laxDeriv η s (conj lam) := by
  unfold laxDeriv
  rw [blk_conjTranspose, dia_conjTranspose, dia_conjTranspose, conjTranspose_zero]
  simp only [conj_chEntry]

/-! ### The gate -/

/-- The point `η/2 + iθ`. -/
def point (η θ : ℝ) : ℂ := η / 2 + θ * Complex.I

lemma conj_point (η θ : ℝ) : conj (point η θ) = η - point η θ := by
  unfold point
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, Complex.conj_I]
  ring

/-- `W_s(θ) = w_s² + sin²θ`. -/
def weight (η : ℝ) (s : ℕ) (θ : ℝ) : ℝ := width η s ^ 2 + Real.sin θ ^ 2

lemma width_pos (hη : 0 < η) : 0 < width η s :=
  Real.sinh_pos_iff.2 (by positivity)

lemma weight_pos (hη : 0 < η) (θ : ℝ) : 0 < weight η s θ := by
  have := width_pos s hη
  unfold weight; positivity

lemma weight_eq (θ : ℝ) : ((width η s ^ 2 : ℝ) : ℂ) - Complex.sinh (point η θ - η / 2) ^ 2
    = ((weight η s θ : ℝ) : ℂ) := by
  rw [show point η θ - η / 2 = θ * Complex.I by unfold point; ring, Complex.sinh_mul_I]
  unfold weight
  push_cast
  linear_combination -(Complex.sin θ ^ 2) * Complex.I_sq

lemma weight_eq' (θ : ℝ) :
    ((width η s ^ 2 : ℝ) : ℂ) - Complex.sinh ((η - point η θ) - η / 2) ^ 2
      = ((weight η s θ : ℝ) : ℂ) := by
  rw [show (η : ℂ) - point η θ - η / 2 = -(point η θ - η / 2) by ring, Complex.sinh_neg, neg_sq,
    weight_eq]

lemma sinh_drift (θ : ℝ) : Complex.sinh (η - 2 * point η θ) = -(Real.sin (2 * θ) : ℂ) * Complex.I := by
  rw [show (η : ℂ) - 2 * point η θ = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by
    unfold point; push_cast; ring, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_neg]
  push_cast; ring

/-- The normalized operator `R_θ = W^{-1/2} L(η/2 + iθ)`. -/
def gateR (η : ℝ) (s : ℕ) (θ : ℝ) : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ :=
  (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) • laxOp η s (point η θ)

lemma gateR_conjTranspose (θ : ℝ) : (gateR η s θ)ᴴ
    = (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) • laxOp η s (η - point η θ) := by
  unfold gateR
  rw [conjTranspose_smul, laxOp_conjTranspose, conj_point,
    show star (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) = _ from Complex.conj_ofReal _]

/-- The adjoint of `R_θ` is `R_{-θ}`. -/
lemma gateR_adjoint (θ : ℝ) : (gateR η s θ)ᴴ = gateR η s (-θ) := by
  rw [gateR_conjTranspose, gateR, show weight η s (-θ) = weight η s θ by
    unfold weight; rw [Real.sin_neg, neg_sq],
    show (η : ℂ) - point η θ = point η (-θ) by unfold point; push_cast; ring]

lemma norm_const (hη : 0 < η) (θ : ℝ) :
    (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ)
      * ((weight η s θ : ℝ) : ℂ) = 1 := by
  have h := weight_pos s hη θ
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.le, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h.ne', Complex.ofReal_one]

/-- The unitary gate of the auxiliary space with `s+1` states at the parameter `θ`. -/
def gate (hη : 0 < η) (θ : ℝ) : Gate (Fin (s + 1)) 2 where
  R := gateR η s θ
  unit_left := by
    have h := laxOp_mul s (η - point η θ) hη.le
    rw [sub_sub_cancel, weight_eq'] at h
    rw [gateR_conjTranspose, gateR, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul,
      norm_const s hη, one_smul]
  unit_right := by
    have h := laxOp_mul s (point η θ) hη.le
    rw [weight_eq] at h
    rw [gateR_conjTranspose, gateR, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul,
      norm_const s hη, one_smul]

/-- `∂R_θ = W^{-1/2} i L' - (sin 2θ/(2W)) R_θ`. -/
def gateD (η : ℝ) (s : ℕ) (θ : ℝ) : Matrix (Fin (s + 1) × Fin 2) (Fin (s + 1) × Fin 2) ℂ :=
  ((((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) * Complex.I) • laxDeriv η s (point η θ)
    + ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) • gateR η s θ

lemma gateD_conjTranspose (θ : ℝ) : (gateD η s θ)ᴴ
    = -((((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) * Complex.I) • laxDeriv η s (η - point η θ)
      + ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) • (gateR η s θ)ᴴ := by
  unfold gateD
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, laxDeriv_conjTranspose, conj_point,
    show star (((Real.sqrt (weight η s θ))⁻¹ : ℝ) * Complex.I : ℂ)
      = -((((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) * Complex.I) by
        change conj _ = _
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg],
    show star ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) = _ from Complex.conj_ofReal _]

/-- **The gate satisfies the relation that makes its rows commute with the dynamics**
(xxz:lem:lax (ii), (v)). -/
theorem drift (hη : 0 < η) (θ : ℝ) :
    DriftGate (gate s hη θ) (bond η) (gateD η s θ) (2 * Real.sinh η) := by
  have hW := weight_pos s hη θ
  have hn := norm_const s hη θ
  have hc : ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) * ((weight η s θ : ℝ) : ℂ)
      = -(Real.sin (2 * θ) : ℂ) / 2 := by
    rw [← Complex.ofReal_mul]
    rw [show -(Real.sin (2 * θ) / (2 * weight η s θ)) * weight η s θ = -Real.sin (2 * θ) / 2 by
      field_simp]
    push_cast; ring
  obtain ⟨c, hc'⟩ : ∃ c, c = ((-(Real.sin (2 * θ) / (2 * weight η s θ)) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (((Real.sqrt (weight η s θ))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have e : (2 * c + u * u * Real.sin (2 * θ)) = 0 := by
    rw [← hu] at hn
    rw [← hc'] at hc
    linear_combination (2 * u * u) * hc - 2 * c * hn
  refine ⟨⟨bondM η, rfl, ?_⟩, ?_, ?_⟩
  · have h := sutherland s (point η θ) hη.le
    change Complex.I • (emb23 (bondM η) * (emb13 (gateR η s θ) * emb12 (gateR η s θ))
      - emb13 (gateR η s θ) * emb12 (gateR η s θ) * emb23 (bondM η))
      = _ • (emb13 (gateR η s θ) * emb12 (gateD η s θ) - emb13 (gateD η s θ) * emb12 (gateR η s θ))
    unfold gateD gateR
    simp only [emb12_smul, emb13_smul, emb12_add, emb13_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, smul_smul]
    rw [← hu, ← hc']
    linear_combination (norm := module) (Complex.I * u * u) • h
  · have h := laxOp_deriv (η := η) s (point η θ)
    rw [sinh_drift] at h
    have h1 := (gate s hη θ).unit_left
    change ((gateR η s θ)ᴴ * gateD η s θ)ᴴ = -((gateR η s θ)ᴴ * gateD η s θ)
    change (gateR η s θ)ᴴ * gateR η s θ = 1 at h1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, gateD_conjTranspose, gateD, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h1,
      gateR_conjTranspose, gateR, Matrix.smul_mul, Matrix.mul_smul, ← hu, ← hc']
    linear_combination (norm := skip) (u * u * Complex.I) • h
    match_scalars
    · ring
    · push_cast at e ⊢
      linear_combination e - u ^ 2 * Complex.sin (2 * θ) * Complex.I_sq
    · ring
  · have h := laxOp_deriv (η := η) s (η - point η θ)
    rw [sub_sub_cancel, show (η : ℂ) - 2 * (η - point η θ) = -(η - 2 * point η θ) by ring,
      Complex.sinh_neg, sinh_drift] at h
    have h1 := (gate s hη θ).unit_right
    change (gateD η s θ * (gateR η s θ)ᴴ)ᴴ = -(gateD η s θ * (gateR η s θ)ᴴ)
    change gateR η s θ * (gateR η s θ)ᴴ = 1 at h1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, gateD_conjTranspose, gateD, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h1,
      gateR_conjTranspose, gateR, Matrix.smul_mul, Matrix.mul_smul, ← hu, ← hc']
    linear_combination (norm := skip) (-(u * u * Complex.I)) • h
    match_scalars
    · ring
    · push_cast at e ⊢
      linear_combination e - u ^ 2 * Complex.sin (2 * θ) * Complex.I_sq
    · ring

end Kpz.EasyAxis
