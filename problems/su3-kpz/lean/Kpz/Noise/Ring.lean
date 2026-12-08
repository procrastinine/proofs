import Kpz.Noise.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The operator algebra of the ring: permutation operators, relabelling of the sites, the
normalized trace and the Hilbert--Schmidt inner product (sec:noise).

A permutation `σ` of the sites acts on configurations by `w ↦ w ∘ σ` and on operators by
relabelling rows and columns (`relabel σ`). Conjugation by the permutation operator `P_{ij}` is
the relabelling by the transposition of `i` and `j`. The inner product `⟨X, Y⟩ = τ(X* Y)` of
`Kpz.Noise.Defs` makes the operators of the ring an inner product space; the instances are
scoped in `Kpz.Noise.HilbertSchmidt`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Relabelling the sites -/

/-- The action `w ↦ w ∘ σ` of a permutation of the sites on configurations. -/
def cfgPerm (σ : Equiv.Perm (Fin L)) : Equiv.Perm (Config d L) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext x; simp
  right_inv w := by funext x; simp

@[simp] theorem cfgPerm_apply (σ : Equiv.Perm (Fin L)) (w : Config d L) (x : Fin L) :
    cfgPerm σ w x = w (σ x) := rfl

theorem cfgPerm_swap_symm (i j : Fin L) :
    (cfgPerm (Equiv.swap i j) : Equiv.Perm (Config d L)).symm = cfgPerm (Equiv.swap i j) := by
  ext w x
  simp [cfgPerm]

/-- Relabelling of the sites of an operator by a permutation `σ`:
`(relabel σ X)(w, w') = X(w ∘ σ, w' ∘ σ)`. It maps a one-site operator at `x` to the same
operator at `σ x`. -/
def relabel (σ : Equiv.Perm (Fin L)) (X : Op d L) : Op d L :=
  X.submatrix (cfgPerm σ) (cfgPerm σ)

theorem relabel_apply (σ : Equiv.Perm (Fin L)) (X : Op d L) (w w' : Config d L) :
    relabel σ X w w' = X (w ∘ σ) (w' ∘ σ) := rfl

theorem relabel_mul (σ : Equiv.Perm (Fin L)) (X Y : Op d L) :
    relabel σ (X * Y) = relabel σ X * relabel σ Y :=
  (submatrix_mul_equiv X Y _ (cfgPerm σ) _).symm

theorem relabel_add (σ : Equiv.Perm (Fin L)) (X Y : Op d L) :
    relabel σ (X + Y) = relabel σ X + relabel σ Y := rfl

theorem relabel_sub (σ : Equiv.Perm (Fin L)) (X Y : Op d L) :
    relabel σ (X - Y) = relabel σ X - relabel σ Y := rfl

theorem relabel_smul (σ : Equiv.Perm (Fin L)) (c : ℂ) (X : Op d L) :
    relabel σ (c • X) = c • relabel σ X := rfl

theorem relabel_zero (σ : Equiv.Perm (Fin L)) : relabel σ (0 : Op d L) = 0 := rfl

theorem relabel_sum {ι : Type*} (σ : Equiv.Perm (Fin L)) (s : Finset ι) (f : ι → Op d L) :
    relabel σ (∑ i ∈ s, f i) = ∑ i ∈ s, relabel σ (f i) := by
  ext w w'
  simp [relabel_apply, Matrix.sum_apply]

theorem relabel_conjTranspose (σ : Equiv.Perm (Fin L)) (X : Op d L) :
    relabel σ Xᴴ = (relabel σ X)ᴴ := rfl

theorem relabel_one (σ : Equiv.Perm (Fin L)) : relabel σ (1 : Op d L) = 1 :=
  submatrix_one_equiv _

theorem trace_relabel (σ : Equiv.Perm (Fin L)) (X : Op d L) :
    trace (relabel σ X) = trace X := by
  unfold relabel Matrix.trace
  exact Fintype.sum_equiv (cfgPerm σ) _ _ fun w => rfl

theorem relabel_diagonal (σ : Equiv.Perm (Fin L)) (f : Config d L → ℂ) :
    relabel σ (diagonal f) = diagonal fun w => f (w ∘ σ) := by
  ext w w'
  rw [relabel_apply, diagonal_apply, diagonal_apply]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  exact (cfgPerm σ).injective h

/-! ### Permutation operators -/

theorem swapOp_apply (i j : Fin L) (w w' : Config d L) :
    (swapOp i j : Op d L) w w' = if w' = w ∘ Equiv.swap i j then 1 else 0 := rfl

theorem swapOp_mul_apply (i j : Fin L) (X : Op d L) (w w' : Config d L) :
    (swapOp i j * X : Op d L) w w' = X (w ∘ Equiv.swap i j) w' := by
  simp [Matrix.mul_apply, swapOp_apply]

theorem eq_comp_swap_iff (i j : Fin L) (w w' : Config d L) :
    w' = w ∘ Equiv.swap i j ↔ w = w' ∘ Equiv.swap i j := by
  constructor <;> (rintro rfl; funext x; simp)

theorem mul_swapOp_apply (i j : Fin L) (X : Op d L) (w w' : Config d L) :
    (X * swapOp i j : Op d L) w w' = X w (w' ∘ Equiv.swap i j) := by
  simp [Matrix.mul_apply, swapOp_apply, eq_comp_swap_iff i j _ w']

/-- Conjugation by `P_{ij}` relabels the sites by the transposition of `i` and `j`. -/
theorem swapOp_conj (i j : Fin L) (X : Op d L) :
    swapOp i j * X * swapOp i j = relabel (Equiv.swap i j) X := by
  ext w w'
  rw [mul_swapOp_apply, swapOp_mul_apply, relabel_apply]

theorem swapOp_mul_self (i j : Fin L) : (swapOp i j : Op d L) * swapOp i j = 1 := by
  ext w w'
  rw [swapOp_mul_apply, swapOp_apply, Matrix.one_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h]; funext x; simp
  · rw [h]; funext x; simp

theorem swapOp_conjTranspose (i j : Fin L) : (swapOp i j : Op d L)ᴴ = swapOp i j := by
  ext w w'
  rw [conjTranspose_apply, swapOp_apply, swapOp_apply]
  rw [apply_ite star, star_one, star_zero]
  exact if_congr (eq_comp_swap_iff i j w' w) rfl rfl

theorem swapOp_apply_self (i j : Fin L) (w : Config d L) :
    (swapOp i j : Op d L) w w = if w i = w j then 1 else 0 := by
  rw [swapOp_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have := congrFun h i
    simpa using this
  · funext x
    by_cases hi : x = i
    · subst hi; simp [h]
    · by_cases hj : x = j
      · subst hj; simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem relabel_swapOp (σ : Equiv.Perm (Fin L)) (i j : Fin L) :
    relabel σ (swapOp i j : Op d L) = swapOp (σ i) (σ j) := by
  ext w w'
  rw [relabel_apply, swapOp_apply, swapOp_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext x
    have := congrFun h (σ.symm x)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this, Function.comp_apply, Equiv.swap_apply_apply]
    rfl
  · funext x
    have := congrFun h (σ x)
    simp only [Function.comp_apply] at this ⊢
    rw [this, Equiv.swap_apply_apply]
    simp

/-! ### The normalized trace and the inner product -/

theorem ntrace_add (X Y : Op d L) : ntrace (X + Y) = ntrace X + ntrace Y := by
  unfold ntrace; rw [trace_add, add_div]

theorem ntrace_sub (X Y : Op d L) : ntrace (X - Y) = ntrace X - ntrace Y := by
  unfold ntrace; rw [trace_sub, sub_div]

theorem ntrace_smul (c : ℂ) (X : Op d L) : ntrace (c • X) = c * ntrace X := by
  unfold ntrace; rw [trace_smul, smul_eq_mul, mul_div_assoc]

theorem ntrace_mul_comm (X Y : Op d L) : ntrace (X * Y) = ntrace (Y * X) := by
  unfold ntrace; rw [trace_mul_comm]

theorem ntrace_conjTranspose (X : Op d L) : ntrace Xᴴ = conj (ntrace X) := by
  unfold ntrace
  rw [trace_conjTranspose, map_div₀, map_pow, Complex.conj_natCast, Complex.star_def]

theorem ntrace_relabel (σ : Equiv.Perm (Fin L)) (X : Op d L) :
    ntrace (relabel σ X) = ntrace X := by
  unfold ntrace; rw [trace_relabel]

theorem ntrace_sum {ι : Type*} (s : Finset ι) (f : ι → Op d L) :
    ntrace (∑ i ∈ s, f i) = ∑ i ∈ s, ntrace (f i) := by
  unfold ntrace; rw [trace_sum, Finset.sum_div]

/-- The number of configurations is not zero as soon as there is one. -/
theorem card_ne_zero (w : Config d L) : ((d : ℂ) ^ L) ≠ 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have : 0 < d := (w ⟨0, hL⟩).pos
    exact pow_ne_zero _ (by exact_mod_cast this.ne')

theorem ip_self (X : Op d L) :
    ip X X = ((∑ w, ∑ w', ‖X w w'‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) ^ L := by
  unfold ip ntrace
  congr 1
  rw [trace, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']

theorem ip_conj_symm (X Y : Op d L) : conj (ip Y X) = ip X Y := by
  unfold ip
  rw [← ntrace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

theorem ip_add_left (X Y Z : Op d L) : ip (X + Y) Z = ip X Z + ip Y Z := by
  unfold ip; rw [conjTranspose_add, Matrix.add_mul, ntrace_add]

theorem ip_smul_left (c : ℂ) (X Y : Op d L) : ip (c • X) Y = conj c * ip X Y := by
  unfold ip; rw [conjTranspose_smul, Matrix.smul_mul, ntrace_smul, Complex.star_def]

/-- The Hilbert--Schmidt inner product `⟨X, Y⟩ = τ(X* Y)` as an inner product space core. -/
@[instance_reducible]
def hsCore : InnerProductSpace.Core ℂ (Op d L) where
  inner X Y := ip X Y
  conj_inner_symm X Y := ip_conj_symm X Y
  re_inner_nonneg X := by
    rw [ip_self, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact div_nonneg (by positivity) (by positivity)
  add_left X Y Z := ip_add_left X Y Z
  smul_left X Y c := ip_smul_left c X Y
  definite X hX := by
    ext w w'
    have h0 := card_ne_zero w
    rw [ip_self, div_eq_zero_iff, or_iff_left h0] at hX
    have hX' : ∑ w, ∑ w', ‖X w w'‖ ^ 2 = 0 := by exact_mod_cast hX
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => Finset.sum_nonneg fun w' _ => by positivity)).1 hX' w (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => by positivity)).1 h1 w'
      (Finset.mem_univ _)
    simpa using h2

/-- The norm `‖X‖ = √τ(X* X)` on the operators of the ring. -/
@[instance_reducible]
def hsNormedAddCommGroup : NormedAddCommGroup (Op d L) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (Op d L) _ _ _ hsCore

attribute [local instance] hsNormedAddCommGroup in
/-- The operators of the ring with the inner product `⟨X, Y⟩ = τ(X* Y)`. -/
@[instance_reducible]
def hsInnerProductSpace : InnerProductSpace ℂ (Op d L) :=
  InnerProductSpace.ofCore hsCore.toCore

namespace HilbertSchmidt
attribute [scoped instance] hsNormedAddCommGroup hsInnerProductSpace
end HilbertSchmidt

open HilbertSchmidt

theorem inner_eq_ip (X Y : Op d L) : inner ℂ X Y = ip X Y := rfl

theorem norm_sq_eq_ip (X : Op d L) : ‖X‖ ^ 2 = (ip X X).re := by
  rw [← inner_eq_ip, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

end Kpz.Noise
