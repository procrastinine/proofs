import Kpz.Noise.Gradient

/-! Change of the one-site basis (proof of thm:noise-diffusion, "in the eigenbasis of `q`").

For a one-site matrix `U`, `tensorPow U` is the operator `U ⊗ ⋯ ⊗ U` on the ring. It commutes
with the permutation operators, and for unitary `U` conjugation by it maps a one-site operator
`A` at `x` to `U A U*` at `x`, commutes with the generator and preserves the inner product. This
reduces statements about the wave of a Hermitian charge `q` to a diagonal charge. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### One-site operators -/

theorem siteOp_apply (x : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) (w w' : Config d L) :
    siteOp x A w w' = if w' = Function.update w x (w' x) then A (w x) (w' x) else 0 := rfl

theorem update_eq_iff (x : Fin L) (w w' : Config d L) :
    w' = Function.update w x (w' x) ↔ w = Function.update w' x (w x) := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    rw [h]
    simp

theorem siteOp_mul_apply (x : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) (X : Op d L)
    (w w' : Config d L) :
    (siteOp x A * X : Op d L) w w' = ∑ a, A (w x) a * X (Function.update w x a) w' := by
  rw [Matrix.mul_apply]
  have hinj : Function.Injective fun a : Fin d => Function.update w x a :=
    fun a b h => by simpa using congrFun h x
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a => Function.update w x a)),
    Finset.sum_image fun a _ b _ h => hinj h]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [siteOp_apply]
    simp
  · intro v _ hv
    rw [siteOp_apply, ite_eq_right, zero_mul]
    intro h
    exact hv (Finset.mem_image.2 ⟨v x, Finset.mem_univ _, h.symm⟩)

theorem mul_siteOp_apply (x : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) (X : Op d L)
    (w w' : Config d L) :
    (X * siteOp x A : Op d L) w w' = ∑ a, X w (Function.update w' x a) * A a (w' x) := by
  rw [Matrix.mul_apply]
  have hinj : Function.Injective fun a : Fin d => Function.update w' x a :=
    fun a b h => by simpa using congrFun h x
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a => Function.update w' x a)),
    Finset.sum_image fun a _ b _ h => hinj h]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [siteOp_apply]
    simp
  · intro v _ hv
    rw [siteOp_apply, ite_eq_right, mul_zero]
    intro h
    exact hv (Finset.mem_image.2 ⟨v x, Finset.mem_univ _, ((update_eq_iff x v w').1 h).symm⟩)

/-! ### Tensor powers -/

/-- The operator `U ⊗ ⋯ ⊗ U` on the ring. -/
def tensorPow (U : Matrix (Fin d) (Fin d) ℂ) : Op d L := fun w w' => ∏ j, U (w j) (w' j)

theorem tensorPow_apply (U : Matrix (Fin d) (Fin d) ℂ) (w w' : Config d L) :
    (tensorPow U : Op d L) w w' = ∏ j, U (w j) (w' j) := rfl

theorem tensorPow_mul (U V : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPow U * tensorPow V : Op d L) = tensorPow (U * V) := by
  ext w w'
  rw [Matrix.mul_apply, tensorPow_apply]
  simp only [tensorPow_apply, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tensorPow_one : (tensorPow (1 : Matrix (Fin d) (Fin d) ℂ) : Op d L) = 1 := by
  ext w w'
  rw [tensorPow_apply, Matrix.one_apply]
  simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left]
  exact if_congr funext_iff.symm rfl rfl

theorem tensorPow_conjTranspose (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPow U : Op d L)ᴴ = tensorPow Uᴴ := by
  ext w w'
  rw [conjTranspose_apply, tensorPow_apply, tensorPow_apply, star_prod]
  rfl

theorem swapOp_mul_tensorPow (i j : Fin L) (U : Matrix (Fin d) (Fin d) ℂ) :
    (swapOp i j * tensorPow U : Op d L) = tensorPow U * swapOp i j := by
  ext w w'
  rw [swapOp_mul_apply, mul_swapOp_apply, tensorPow_apply, tensorPow_apply]
  rw [← Equiv.prod_comp (Equiv.swap i j) fun k => U (w k) ((w' ∘ Equiv.swap i j) k)]
  simp

theorem tensorPow_update (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin L) (w w' : Config d L)
    (a : Fin d) :
    (tensorPow U : Op d L) w (Function.update w' x a)
      = U (w x) a * ∏ k ∈ ({x}ᶜ : Finset (Fin L)), U (w k) (w' k) := by
  rw [tensorPow_apply, Fintype.prod_eq_mul_prod_compl x, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (by simpa using hk)]

theorem tensorPow_update_left (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin L) (w w' : Config d L)
    (a : Fin d) :
    (tensorPow U : Op d L) (Function.update w x a) w'
      = U a (w' x) * ∏ k ∈ ({x}ᶜ : Finset (Fin L)), U (w k) (w' k) := by
  rw [tensorPow_apply, Fintype.prod_eq_mul_prod_compl x, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (by simpa using hk)]

/-- `U^{⊗L} A_x = B_x U^{⊗L}` whenever `U A = B U`. -/
theorem tensorPow_mul_siteOp {U A B : Matrix (Fin d) (Fin d) ℂ} (h : U * A = B * U)
    (x : Fin L) : (tensorPow U * siteOp x A : Op d L) = siteOp x B * tensorPow U := by
  ext w w'
  rw [mul_siteOp_apply, siteOp_mul_apply]
  simp only [tensorPow_update, tensorPow_update_left]
  have h1 := congrFun (congrFun h (w x)) (w' x)
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  calc ∑ a, (U (w x) a * ∏ k ∈ ({x}ᶜ : Finset (Fin L)), U (w k) (w' k)) * A a (w' x)
      = (∑ a, U (w x) a * A a (w' x)) * ∏ k ∈ ({x}ᶜ : Finset (Fin L)), U (w k) (w' k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a, B (w x) a * U a (w' x)) * ∏ k ∈ ({x}ᶜ : Finset (Fin L)), U (w k) (w' k) := by
        rw [h1]
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring

/-! ### Conjugation by a unitary tensor power -/

/-- Conjugation `X ↦ U^{⊗L} X (U^{⊗L})*`. -/
def conjU (U : Matrix (Fin d) (Fin d) ℂ) (X : Op d L) : Op d L :=
  tensorPow U * X * tensorPow Uᴴ

theorem tensorPow_unitary {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) :
    (tensorPow Uᴴ * tensorPow U : Op d L) = 1 := by
  rw [tensorPow_mul, hU, tensorPow_one]

theorem conjU_bondSwap_mul {U : Matrix (Fin d) (Fin d) ℂ} (j : Fin L) (X : Op d L) :
    conjU U (bondSwap j * X) = bondSwap j * conjU U X := by
  unfold conjU bondSwap
  rw [← Matrix.mul_assoc, ← swapOp_mul_tensorPow, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem conjU_mul_bondSwap {U : Matrix (Fin d) (Fin d) ℂ} (j : Fin L) (X : Op d L) :
    conjU U (X * bondSwap j) = conjU U X * bondSwap j := by
  unfold conjU bondSwap
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swapOp_mul_tensorPow, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem conjU_add (U : Matrix (Fin d) (Fin d) ℂ) (X Y : Op d L) :
    conjU U (X + Y) = conjU U X + conjU U Y := by
  unfold conjU; rw [Matrix.mul_add, Matrix.add_mul]

theorem conjU_sub (U : Matrix (Fin d) (Fin d) ℂ) (X Y : Op d L) :
    conjU U (X - Y) = conjU U X - conjU U Y := by
  unfold conjU; rw [Matrix.mul_sub, Matrix.sub_mul]

theorem conjU_smul (U : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (X : Op d L) :
    conjU U (c • X) = c • conjU U X := by
  unfold conjU; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem conjU_sum {ι : Type*} (U : Matrix (Fin d) (Fin d) ℂ) (s : Finset ι) (f : ι → Op d L) :
    conjU U (∑ i ∈ s, f i) = ∑ i ∈ s, conjU U (f i) := by
  unfold conjU; rw [Finset.mul_sum, Finset.sum_mul]

/-- Conjugation by `U^{⊗L}` commutes with the generator. -/
theorem conjU_generator (U : Matrix (Fin d) (Fin d) ℂ) (J r : ℝ) (X : Op d L) :
    conjU U (generator J r X) = generator J r (conjU U X) := by
  unfold generator
  rw [conjU_add, conjU_smul, conjU_smul, conjU_sum, conjU_sum]
  simp only [conjU_sub, conjU_bondSwap_mul, conjU_mul_bondSwap]

/-- Conjugation by a unitary `U^{⊗L}` maps `A_x` to `(U A U*)_x`. -/
theorem conjU_siteOp {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (x : Fin L)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    conjU U (siteOp x A : Op d L) = siteOp x (U * A * Uᴴ) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h : U * A = U * A * Uᴴ * U := by
    rw [Matrix.mul_assoc (U * A), hU, Matrix.mul_one]
  unfold conjU
  rw [tensorPow_mul_siteOp h, Matrix.mul_assoc, tensorPow_mul, hU', tensorPow_one,
    Matrix.mul_one]

/-- Conjugation by a unitary `U^{⊗L}` preserves the inner product. -/
theorem ip_conjU {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (X Y : Op d L) :
    ip (conjU U X) (conjU U Y) = ip X Y := by
  unfold ip conjU
  rw [conjTranspose_mul, conjTranspose_mul, tensorPow_conjTranspose, tensorPow_conjTranspose,
    conjTranspose_conjTranspose]
  have : tensorPow U * (Xᴴ * tensorPow Uᴴ) * (tensorPow U * Y * tensorPow Uᴴ)
      = tensorPow U * (Xᴴ * (tensorPow Uᴴ * tensorPow U) * Y * tensorPow Uᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [this, tensorPow_unitary hU, Matrix.mul_one, ntrace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, tensorPow_unitary hU, Matrix.mul_one]

theorem susceptibility_conj {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) : susceptibility (U * A * Uᴴ) = susceptibility A := by
  unfold susceptibility
  have : U * A * Uᴴ * (U * A * Uᴴ) = U * (A * A * Uᴴ) := by
    rw [Matrix.mul_assoc (U * A), ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Conjugation by a unitary `U^{⊗L}` maps the wave of `q` to the wave of `U q U*`. -/
theorem conjU_wave {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) :
    conjU U (wave L q k) = wave L (U * q * Uᴴ) k := by
  unfold wave
  rw [conjU_smul, conjU_sum, susceptibility_conj hU]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjU_smul, conjU_siteOp hU]

end Kpz.Noise
