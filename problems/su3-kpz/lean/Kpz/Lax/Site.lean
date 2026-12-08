import Mathlib

/-!
# Matrix-unit systems, partial traces and local site operators

`Kpz.Lax` (finite-dimensional algebra). This file sets up the bookkeeping for tensor products of
matrix algebras used throughout `Kpz/Lax` and `Kpz/CurrentBound`.

* `MU A n`: a system of matrix units `E a b` (`a b : n`) in a `ℂ`-algebra `A`
  (`E a b * E c e = δ_bc E a e`, `Σ_a E a a = 1`). Its *partial trace* is
  `ptr x = |n|⁻¹ Σ_{a,b} E a b * x * E b a`; for the matrix units of one tensor factor this is
  the normalized partial trace over that factor, tensored with the identity
  (`(A ⊗ m) ↦ A ⊗ τ(m) 1`). It is the orthogonal projection onto the commutant of the units.
* `Cfg d r = Fin r → Fin d`: basis configurations of `(ℂ^d)^{⊗r}` (the word basis of the sites);
  `loc j o` is the one-site operator `o ∈ M_d(ℂ)` acting on site `j`.
* `siteMU j`: the matrix units `loc j (eu a b)` of site `j`.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.Lax

/-! ## Matrix-unit systems -/

/-- A system of matrix units indexed by `n` in a `ℂ`-algebra `A`. -/
structure MU (A : Type*) [Ring A] [Algebra ℂ A] (n : Type*) [Fintype n] [DecidableEq n] where
  E : n → n → A
  mul_E : ∀ a b c e, E a b * E c e = if b = c then E a e else 0
  sum_E : ∑ a, E a a = 1

namespace MU

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : Type*} [Fintype n] [DecidableEq n]
variable (U : MU A n)

/-- `x` commutes with all matrix units of `U` (acts trivially on that tensor factor). -/
def Comm (x : A) : Prop := ∀ a b, x * U.E a b = U.E a b * x

/-- The (normalized) partial trace over the tensor factor of `U`, tensored with the identity. -/
def ptr (x : A) : A := ((Fintype.card n : ℂ))⁻¹ • ∑ a, ∑ b, U.E a b * x * U.E b a

lemma sum_E_mul_E (x : A) (c e : n) :
    ∑ a, ∑ b, U.E a b * x * U.E b a * U.E c e = ∑ b, U.E c b * x * U.E b e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [mul_assoc, U.mul_E]
  simp [Finset.sum_ite_eq', ← mul_assoc]

lemma sum_E_mul_E' (x : A) (c e : n) :
    ∑ a, ∑ b, U.E c e * (U.E a b * x * U.E b a) = ∑ b, U.E c b * x * U.E b e := by
  simp_rw [← mul_assoc, U.mul_E]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.sum_ite_eq']

lemma comm_ptr (x : A) : U.Comm (U.ptr x) := by
  intro c e
  unfold ptr
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [U.sum_E_mul_E x c e, U.sum_E_mul_E' x c e]

lemma sum_E_E : ∑ a, ∑ b, U.E a b * U.E b a = (Fintype.card n : ℂ) • (1 : A) := by
  simp_rw [U.mul_E]
  simp only [if_true]
  rw [Finset.sum_comm]
  simp [U.sum_E, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

lemma ptr_of_comm [Nonempty n] {x : A} (hx : U.Comm x) : U.ptr x = x := by
  unfold ptr
  have : ∑ a, ∑ b, U.E a b * x * U.E b a = ∑ a, ∑ b, x * (U.E a b * U.E b a) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [← hx a b, mul_assoc]
  rw [this]
  simp_rw [← Finset.mul_sum]
  rw [U.sum_E_E, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

lemma ptr_ptr [Nonempty n] (x : A) : U.ptr (U.ptr x) = U.ptr x := U.ptr_of_comm (U.comm_ptr x)

lemma ptr_mul_left {y : A} (hy : U.Comm y) (x : A) : U.ptr (y * x) = y * U.ptr x := by
  unfold ptr
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [← mul_assoc, ← hy, mul_assoc, mul_assoc, mul_assoc]

lemma ptr_mul_right {y : A} (hy : U.Comm y) (x : A) : U.ptr (x * y) = U.ptr x * y := by
  unfold ptr
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_assoc, mul_assoc, hy, ← mul_assoc, ← mul_assoc]

lemma ptr_add (x y : A) : U.ptr (x + y) = U.ptr x + U.ptr y := by
  unfold ptr
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  noncomm_ring

lemma ptr_smul (c : ℂ) (x : A) : U.ptr (c • x) = c • U.ptr x := by
  unfold ptr
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_smul_comm, smul_mul_assoc]

/-- The partial trace as a linear map. -/
def ptrL : A →ₗ[ℂ] A where
  toFun := U.ptr
  map_add' := U.ptr_add
  map_smul' := U.ptr_smul

@[simp] lemma ptrL_apply (x : A) : U.ptrL x = U.ptr x := rfl

lemma ptr_zero : U.ptr 0 = 0 := U.ptrL.map_zero

lemma ptr_sub (x y : A) : U.ptr (x - y) = U.ptr x - U.ptr y := U.ptrL.map_sub x y

lemma ptr_neg (x : A) : U.ptr (-x) = -U.ptr x := U.ptrL.map_neg x

lemma ptr_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    U.ptr (∑ i ∈ s, f i) = ∑ i ∈ s, U.ptr (f i) := map_sum U.ptrL f s

lemma ptr_E (a b : n) :
    U.ptr (U.E a b) = if a = b then ((Fintype.card n : ℂ))⁻¹ • (1 : A) else 0 := by
  unfold ptr
  have : ∀ c e, U.E c e * U.E a b * U.E e c = if e = a ∧ b = e then U.E c c else 0 := by
    intro c e
    rw [U.mul_E]
    by_cases h1 : e = a
    · rw [if_pos h1, U.mul_E]
      by_cases h2 : b = e <;> simp [h1, h2]
    · rw [if_neg h1, zero_mul]; simp [h1]
  simp_rw [this]
  by_cases hab : a = b
  · subst hab
    have h2 : ∀ c, (∑ e, if e = a ∧ a = e then U.E c c else 0) = U.E c c := by
      intro c
      rw [Finset.sum_eq_single a]
      · simp
      · intro e _ he; simp [he]
      · simp
    simp_rw [h2, U.sum_E]
    simp
  · simp only [hab, if_false]
    rw [smul_eq_zero]; right
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro e _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hab (h1 ▸ h2).symm

lemma comm_one : U.Comm 1 := fun a b => by simp

lemma comm_mul {x y : A} (hx : U.Comm x) (hy : U.Comm y) : U.Comm (x * y) := by
  intro a b; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

lemma comm_add {x y : A} (hx : U.Comm x) (hy : U.Comm y) : U.Comm (x + y) := by
  intro a b; rw [add_mul, mul_add, hx, hy]

lemma comm_smul (c : ℂ) {x : A} (hx : U.Comm x) : U.Comm (c • x) := by
  intro a b; rw [smul_mul_assoc, mul_smul_comm, hx]

lemma comm_sum {ι : Type*} (s : Finset ι) {f : ι → A} (hf : ∀ i ∈ s, U.Comm (f i)) :
    U.Comm (∑ i ∈ s, f i) := by
  intro a b
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => hf i hi a b)

lemma comm_neg {x : A} (hx : U.Comm x) : U.Comm (-x) := by
  intro a b; rw [neg_mul, mul_neg, hx]

lemma comm_sub {x y : A} (hx : U.Comm x) (hy : U.Comm y) : U.Comm (x - y) := by
  rw [sub_eq_add_neg]; exact U.comm_add hx (U.comm_neg hy)

lemma comm_algebraMap (c : ℂ) : U.Comm (algebraMap ℂ A c) := by
  intro a b; rw [Algebra.commutes]

variable {n' : Type*} [Fintype n'] [DecidableEq n']

/-- Two unit systems whose units commute. -/
def Commutes (V : MU A n') : Prop :=
  ∀ a b c e, U.E a b * V.E c e = V.E c e * U.E a b

lemma comm_ptr_of_comm (V : MU A n') (hUV : U.Commutes V) {x : A} (hx : U.Comm x) :
    U.Comm (V.ptr x) := by
  intro a b
  rw [← V.ptr_mul_left (fun c e => (hUV a b c e)), ← V.ptr_mul_right (fun c e => (hUV a b c e)),
    hx]

lemma ptr_comm_ptr (V : MU A n') (hUV : U.Commutes V) (x : A) :
    U.ptr (V.ptr x) = V.ptr (U.ptr x) := by
  have h : ∀ a b, U.E a b * V.ptr x * U.E b a = V.ptr (U.E a b * x * U.E b a) := by
    intro a b
    rw [V.ptr_mul_right (fun c e => hUV b a c e), V.ptr_mul_left (fun c e => hUV a b c e)]
  show ((Fintype.card n : ℂ))⁻¹ • ∑ a, ∑ b, U.E a b * V.ptr x * U.E b a
    = V.ptr (((Fintype.card n : ℂ))⁻¹ • ∑ a, ∑ b, U.E a b * x * U.E b a)
  simp_rw [h]
  rw [V.ptr_smul, V.ptr_sum]
  simp_rw [V.ptr_sum]

/-! ### Block matrices over the commutant

`U.blk F = Σ_{x,y} F x y * E x y` for a matrix `F` of elements of the commutant of `U`;
this identifies `A` with `M_n(commutant)`, and products, partial traces and adjoints become
entrywise operations. -/

/-- All entries of `F` commute with the units of `U`. -/
def CommF (F : n → n → A) : Prop := ∀ x y, U.Comm (F x y)

/-- The block matrix with entries `F x y`. -/
def blk (F : n → n → A) : A := ∑ x, ∑ y, F x y * U.E x y

lemma blk_mul {F F' : n → n → A} (hF' : U.CommF F') :
    U.blk F * U.blk F' = U.blk (fun x z => ∑ y, F x y * F' y z) := by
  unfold blk
  rw [Finset.sum_mul]
  have : ∀ x, (∑ y, F x y * U.E x y) * ∑ x', ∑ z, F' x' z * U.E x' z
      = ∑ z, (∑ y, F x y * F' y z) * U.E x z := by
    intro x
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h2 : ∀ y x' z, F x y * U.E x y * (F' x' z * U.E x' z)
        = if y = x' then F x y * F' y z * U.E x z else 0 := by
      intro y x' z
      rw [mul_assoc, ← mul_assoc (U.E x y), ← hF' x' z x y, mul_assoc, U.mul_E]
      split_ifs with h
      · subst h; noncomm_ring
      · simp
    simp_rw [h2]
    have h3 : ∀ y, (∑ x', ∑ z, if y = x' then F x y * F' y z * U.E x z else 0)
        = ∑ z, F x y * F' y z * U.E x z := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; apply Finset.sum_eq_zero; intro z _; rw [if_neg (Ne.symm hb)]
      · simp
    simp_rw [h3]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  simp_rw [this]

lemma blk_add (F F' : n → n → A) : U.blk (F + F') = U.blk F + U.blk F' := by
  unfold blk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  simp [add_mul]

lemma blk_sub (F F' : n → n → A) : U.blk (F - F') = U.blk F - U.blk F' := by
  unfold blk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro y _
  simp [sub_mul]

lemma blk_smul (c : ℂ) (F : n → n → A) : U.blk (c • F) = c • U.blk F := by
  unfold blk
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  simp [smul_mul_assoc]

lemma mul_blk (M : A) (F : n → n → A) :
    M * U.blk F = U.blk (fun x y => M * F x y) := by
  unfold blk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [mul_assoc]

lemma blk_mul_right {M : A} (hM : U.Comm M) (F : n → n → A) :
    U.blk F * M = U.blk (fun x y => F x y * M) := by
  unfold blk
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [mul_assoc, ← hM, mul_assoc]

lemma blk_diag (M : A) : U.blk (fun x y => if x = y then M else 0) = M := by
  unfold blk
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, U.sum_E, mul_one]

lemma blk_one : U.blk (fun x y => if x = y then (1 : A) else 0) = 1 := U.blk_diag 1

lemma ptr_blk {F : n → n → A} (hF : U.CommF F) :
    U.ptr (U.blk F) = ((Fintype.card n : ℂ))⁻¹ • ∑ x, F x x := by
  unfold blk
  rw [U.ptr_sum]
  simp_rw [U.ptr_sum, U.ptr_mul_left (hF _ _), U.ptr_E]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_smul_comm,
    mul_one]
  rw [Finset.smul_sum]

lemma commF_blk_of {F : n → n → A} (hF : U.CommF F) (x y : n) : U.Comm (F x y) := hF x y

end MU

/-! ## Traces in matrix algebras -/

namespace MU

variable {m : Type*} [Fintype m] [DecidableEq m] {n : Type*} [Fintype n] [DecidableEq n]
variable (U : MU (Matrix m m ℂ) n)

lemma trace_ptr [Nonempty n] (x : Matrix m m ℂ) : trace (U.ptr x) = trace x := by
  unfold ptr
  have h1 : ∀ a b, trace (U.E a b * x * U.E b a) = trace (x * U.E b b) := by
    intro a b
    rw [trace_mul_comm, ← mul_assoc, trace_mul_comm, U.mul_E, if_pos rfl]
  have h2 : ∀ a, ∑ b, trace (U.E a b * x * U.E b a) = trace x := by
    intro a
    simp_rw [h1]
    rw [← trace_sum, ← Finset.mul_sum, U.sum_E, mul_one]
  rw [trace_smul, trace_sum]
  simp_rw [trace_sum, h2]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

lemma trace_mul_E [Nonempty n] {k : Matrix m m ℂ} (hk : U.Comm k) (a b : n) :
    trace (k * U.E a b) = if a = b then ((Fintype.card n : ℂ))⁻¹ * trace k else 0 := by
  rw [← U.trace_ptr, U.ptr_mul_left hk, U.ptr_E]
  split_ifs <;> simp [trace_smul, mul_comm]

/-- Units closed under conjugate transpose. -/
def Star : Prop := ∀ a b, (U.E a b)ᴴ = U.E b a

lemma ptr_conjTranspose (hU : U.Star) (x : Matrix m m ℂ) : (U.ptr x)ᴴ = U.ptr xᴴ := by
  unfold ptr
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_mul, star_inv₀, star_natCast]
  apply congrArg (fun y : Matrix m m ℂ => ((Fintype.card n : ℂ))⁻¹ • y)
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hU, hU, mul_assoc]

lemma trace_conjTranspose_ptr [Nonempty n] (hU : U.Star) (x y : Matrix m m ℂ) :
    trace (xᴴ * U.ptr y) = trace ((U.ptr x)ᴴ * y) := by
  rw [U.ptr_conjTranspose hU, ← U.trace_ptr (xᴴ * U.ptr y), U.ptr_mul_right (U.comm_ptr y),
    ← U.trace_ptr (U.ptr xᴴ * y), U.ptr_mul_left (U.comm_ptr _)]

end MU

/-! ## Local operators on a chain of sites -/

/-- Basis configurations (words) of `r` sites with `d` letters. -/
abbrev Cfg (d r : ℕ) := Fin r → Fin d

/-- Matrix units of `M_d(ℂ)`: `eu a b = |a⟩⟨b|`. -/
def eu {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1

lemma eu_apply {d : ℕ} (a b i j : Fin d) : eu a b i j = if a = i ∧ b = j then 1 else 0 := rfl

lemma eu_mul_eu {d : ℕ} (a b c e : Fin d) : eu a b * eu c e = if b = c then eu a e else 0 := by
  unfold eu
  split_ifs with h
  · subst h; rw [single_mul_single_same, mul_one]
  · exact single_mul_single_of_ne (c := (1 : ℂ)) a b c h 1

lemma sum_eu_diag {d : ℕ} : ∑ a : Fin d, eu a a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [eu_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro a _; rw [if_neg]
    rintro ⟨h1, h2⟩; exact h (h1.symm.trans h2)

lemma conjTranspose_eu {d : ℕ} (a b : Fin d) : (eu a b)ᴴ = eu b a := by
  ext i j
  simp only [conjTranspose_apply, eu_apply]
  by_cases h1 : b = i <;> by_cases h2 : a = j <;> simp [h1, h2, eq_comm]

lemma matrix_eq_sum_eu {d : ℕ} (o : Matrix (Fin d) (Fin d) ℂ) :
    o = ∑ a, ∑ b, o a b • eu a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, eu_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _; simp [ha]
  · simp

variable {d r : ℕ}

/-- The one-site operator `o ∈ M_d(ℂ)` acting on site `j` of `(ℂ^d)^{⊗r}`. -/
def loc (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  fun w w' => if w' = Function.update w j (w' j) then o (w j) (w' j) else 0

lemma sum_update (w : Cfg d r) (j : Fin r) (F : Cfg d r → Fin d → ℂ) :
    ∑ u : Cfg d r, (if u = Function.update w j (u j) then F u (u j) else 0)
      = ∑ a : Fin d, F (Function.update w j a) a := by
  have h : ∀ u : Cfg d r, (if u = Function.update w j (u j) then F u (u j) else 0)
      = ∑ a : Fin d, if u = Function.update w j a then F u a else 0 := by
    intro u
    by_cases hu : u = Function.update w j (u j)
    · rw [if_pos hu, Finset.sum_eq_single (u j)]
      · rw [if_pos hu]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        rw [h']; simp
      · simp
    · rw [if_neg hu]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]
      intro h'
      apply hu
      have : u j = a := by rw [h']; simp
      rw [this]; exact h'
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq']
  simp

lemma loc_mul_apply (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Cfg d r) (Cfg d r) ℂ)
    (w w' : Cfg d r) :
    (loc j o * M) w w' = ∑ a, o (w j) a * M (Function.update w j a) w' := by
  rw [Matrix.mul_apply]
  unfold loc
  have := sum_update w j (fun u a => o (w j) a * M u w')
  rw [← this]
  apply Finset.sum_congr rfl; intro u _
  split_ifs <;> simp

lemma update_eq_iff (w u : Cfg d r) (j : Fin r) :
    u = Function.update w j (u j) ↔ w = Function.update u j (w j) := by
  constructor
  · intro h; funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have := congrFun h i
      rw [Function.update_of_ne hi] at this
      exact this.symm
  · intro h; funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have := congrFun h i
      rw [Function.update_of_ne hi] at this
      exact this.symm

lemma mul_loc_apply (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Cfg d r) (Cfg d r) ℂ)
    (w w' : Cfg d r) :
    (M * loc j o) w w' = ∑ a, M w (Function.update w' j a) * o a (w' j) := by
  rw [Matrix.mul_apply]
  unfold loc
  have := sum_update w' j (fun u a => M w u * o a (w' j))
  rw [← this]
  apply Finset.sum_congr rfl; intro u _
  by_cases h : w' = Function.update u j (w' j)
  · rw [if_pos h, if_pos ((update_eq_iff w' u j).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((update_eq_iff w' u j).1 h'))]; simp

lemma loc_apply_update (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) (w : Cfg d r) (a : Fin d) :
    loc j o w (Function.update w j a) = o (w j) a := by
  unfold loc; simp

lemma loc_mul_loc (j : Fin r) (o o' : Matrix (Fin d) (Fin d) ℂ) :
    loc j o * loc j o' = loc j (o * o') := by
  ext w w'
  rw [loc_mul_apply]
  unfold loc
  by_cases h : w' = Function.update w j (w' j)
  · rw [if_pos h, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [if_pos]
    · simp
    · funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        have := congrFun h i
        rwa [Function.update_of_ne hi] at this
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro a _
    rw [if_neg, mul_zero]
    intro h'; apply h
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · have := congrFun h' i
      rw [Function.update_of_ne hi, Function.update_of_ne hi] at this
      rw [Function.update_of_ne hi]; exact this

lemma loc_one (j : Fin r) : loc j (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext w w'
  unfold loc
  simp only [Matrix.one_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (h1.trans (by rw [← h2]; simp)) (Ne.symm h)
    · rfl
    · rfl

lemma loc_add (j : Fin r) (o o' : Matrix (Fin d) (Fin d) ℂ) :
    loc j (o + o') = loc j o + loc j o' := by
  ext w w'
  by_cases h : w' = Function.update w j (w' j)
  · simp only [Matrix.add_apply, loc, if_pos h]
  · simp only [Matrix.add_apply, loc, if_neg h, add_zero]

lemma loc_smul (j : Fin r) (c : ℂ) (o : Matrix (Fin d) (Fin d) ℂ) :
    loc j (c • o) = c • loc j o := by
  ext w w'
  by_cases h : w' = Function.update w j (w' j)
  · simp only [Matrix.smul_apply, loc, if_pos h]
  · simp only [Matrix.smul_apply, loc, if_neg h, smul_zero]

lemma loc_zero (j : Fin r) : loc j (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext w w'; unfold loc; split_ifs <;> simp

/-- `loc j` as a linear map. -/
def locL (j : Fin r) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ where
  toFun := loc j
  map_add' := loc_add j
  map_smul' := loc_smul j

lemma loc_sum (j : Fin r) {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    loc j (∑ i ∈ s, f i) = ∑ i ∈ s, loc j (f i) := map_sum (locL j) f s

lemma loc_sub (j : Fin r) (o o' : Matrix (Fin d) (Fin d) ℂ) :
    loc j (o - o') = loc j o - loc j o' := (locL j).map_sub o o'

lemma loc_apply (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) (w w' : Cfg d r) :
    loc j o w w' = if w' = Function.update w j (w' j) then o (w j) (w' j) else 0 := rfl

lemma conjTranspose_loc (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    (loc j o)ᴴ = loc j oᴴ := by
  ext w w'
  rw [conjTranspose_apply, loc_apply, loc_apply]
  by_cases h : w' = Function.update w j (w' j)
  · rw [if_pos h, if_pos ((update_eq_iff w w' j).1 h)]
    simp [conjTranspose_apply]
  · rw [if_neg h, if_neg (fun h' => h ((update_eq_iff w w' j).2 h'))]
    simp

lemma loc_comm {i j : Fin r} (hij : i ≠ j) (o o' : Matrix (Fin d) (Fin d) ℂ) :
    loc i o * loc j o' = loc j o' * loc i o := by
  ext w w'
  rw [loc_mul_apply, mul_loc_apply]
  have hL : ∀ b, b ≠ w' i → o (w i) b * loc j o' (Function.update w i b) w' = 0 := by
    intro b hb
    rw [loc_apply, if_neg, mul_zero]
    intro h'
    have := congrFun h' i
    rw [Function.update_of_ne hij, Function.update_self] at this
    exact hb this.symm
  have hR : ∀ b, b ≠ w i → loc j o' w (Function.update w' i b) * o b (w' i) = 0 := by
    intro b hb
    rw [loc_apply, if_neg, zero_mul]
    intro h'
    have := congrFun h' i
    rw [Function.update_self, Function.update_of_ne hij] at this
    exact hb this
  rw [Finset.sum_eq_single (w' i) (fun b _ hb => hL b hb) (by simp),
    Finset.sum_eq_single (w i) (fun b _ hb => hR b hb) (by simp), loc_apply, loc_apply]
  simp only [Function.update_of_ne (Ne.symm hij)]
  by_cases h : ∀ k, k ≠ i → k ≠ j → w k = w' k
  · rw [if_pos, if_pos]
    · ring
    · funext k
      by_cases hk : k = j
      · subst hk; simp [Function.update_of_ne (Ne.symm hij)]
      · rw [Function.update_of_ne hk]
        by_cases hk' : k = i
        · subst hk'; simp
        · rw [Function.update_of_ne hk']; exact (h k hk' hk).symm
    · funext k
      by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk]
        by_cases hk' : k = i
        · subst hk'; simp
        · rw [Function.update_of_ne hk']; exact (h k hk' hk).symm
  · push_neg at h
    obtain ⟨k, hki, hkj, hk⟩ := h
    rw [if_neg, if_neg]
    · simp
    · intro h'
      have := congrFun h' k
      rw [Function.update_of_ne hki, Function.update_of_ne hkj] at this
      exact hk this.symm
    · intro h'
      have := congrFun h' k
      rw [Function.update_of_ne hkj, Function.update_of_ne hki] at this
      exact hk this.symm

/-- The matrix units of site `j`. -/
def siteMU (j : Fin r) : MU (Matrix (Cfg d r) (Cfg d r) ℂ) (Fin d) where
  E a b := loc j (eu a b)
  mul_E a b c e := by
    rw [loc_mul_loc, eu_mul_eu]; split_ifs <;> simp [loc_zero]
  sum_E := by rw [← loc_sum, sum_eu_diag, loc_one]

lemma siteMU_E (j : Fin r) (a b : Fin d) : (siteMU j).E a b = loc j (eu a b) := rfl

lemma siteMU_star (j : Fin r) : (siteMU (d := d) j).Star := by
  intro a b; simp [siteMU_E, conjTranspose_loc, conjTranspose_eu]

lemma siteMU_commutes {i j : Fin r} (hij : i ≠ j) :
    (siteMU (d := d) i).Commutes (siteMU j) := by
  intro a b c e; exact loc_comm hij _ _

lemma comm_loc_of_ne {i j : Fin r} (hij : i ≠ j) (o : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU j).Comm (loc i o) := by
  intro a b; exact loc_comm hij _ _

lemma loc_eq_sum (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    loc j o = ∑ a, ∑ b, o a b • (siteMU j).E a b := by
  conv_lhs => rw [matrix_eq_sum_eu o]
  rw [loc_sum]; apply Finset.sum_congr rfl; intro a _
  rw [loc_sum]; apply Finset.sum_congr rfl; intro b _
  rw [loc_smul]; rfl

lemma comm_loc_iff (j : Fin r) {x : Matrix (Cfg d r) (Cfg d r) ℂ} (hx : (siteMU j).Comm x)
    (o : Matrix (Fin d) (Fin d) ℂ) : x * loc j o = loc j o * x := by
  rw [loc_eq_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [mul_smul_comm, smul_mul_assoc, hx]

end Kpz.Lax
