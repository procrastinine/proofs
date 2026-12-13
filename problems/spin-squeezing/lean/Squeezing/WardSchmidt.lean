module

public import Squeezing.WardWeight
public import Mathlib.Analysis.InnerProductSpace.SingularValues

@[expose] public section

/-!
# Schmidt decomposition for a reflected pair

Across a reflection plane the right tensor factor is a conjugate copy
of the left. A product vector has the inner product of a rank-one matrix.
We will need the vectors obtained by copying either set of Schmidt
vectors to the other side while keeping the same coefficients.
-/

noncomputable section
namespace Squeezing.Ward
open scoped InnerProductSpace Topology

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- An identification of the full space with a tensor product of equal
halves, with the conjugate complex structure on the right half. -/
structure Halves (V F : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  pair : F → F → V
  product : ∀ x y u v, inner ℂ (pair x y) (pair u v) = inner ℂ x u * inner ℂ v y
  dimension : Module.finrank ℂ V = (Module.finrank ℂ F)^2

namespace Halves
variable (p : Halves V F)

/-- Superposition with nonnegative Schmidt coefficients. -/
def packet {ι : Type*} [Fintype ι] (s : ι → ℝ) (x y : ι → F) : V :=
  ∑ i, (s i : ℂ) • p.pair (x i) (y i)

/-- Terms of weight zero may use the zero vector on either side. -/
def Frame {ι : Type*} (s : ι → ℝ) (x : ι → F) : Prop :=
  (∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) ∧ ∀ i, s i ≠ 0 → ‖x i‖ = 1

theorem packet_norm {ι : Type*} [Fintype ι] {s : ι → ℝ} {x y : ι → F}
    (hx : Frame s x) (hy : Frame s y) : ‖p.packet s x y‖^2 = ∑ i, (s i)^2 := by
  classical
  rw [← norm_square, packet, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · by_cases hz : s i = 0
    · simp [hz]
    rw [inner_smul_left, inner_smul_right, p.product,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx.2 i hz, hy.2 i hz]
    simp [sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, p.product, hx.1 i j (Ne.symm hji)]
    simp
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

variable [FiniteDimensional ℂ F] [Nontrivial F]

private theorem tensors_ext (b : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F)
    {u v : V} (h : ∀ i j, inner ℂ (p.pair (b i) (b j)) u =
      inner ℂ (p.pair (b i) (b j)) v) : u = v := by
  let n := Module.finrank ℂ F
  let : NeZero n := ⟨(Module.finrank_pos (R := ℂ) (M := F)).ne'⟩
  let t (ij : Fin n × Fin n) := p.pair (b ij.1) (b ij.2)
  have ho : Orthonormal ℂ t := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i,j⟩ ⟨i',j'⟩
    simp [t, p.product, b.inner_eq_ite, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hd : Fintype.card (Fin n × Fin n) = Module.finrank ℂ V := by
    simp [p.dimension,n,sq]
  let B := basisOfOrthonormalOfCardEqFinrank ho hd
  have hB : (B : Fin n × Fin n → V) = t := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let e := B.toOrthonormalBasis (by rw [hB]; exact ho)
  have he : (e : Fin n × Fin n → V) = t :=
    (Module.Basis.coe_toOrthonormalBasis _ _).trans hB
  apply e.repr.injective
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [e.repr_apply_apply, e.repr_apply_apply, he]
  exact h i j

omit [FiniteDimensional ℂ F] [Nontrivial F] in
private theorem matrix (b : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F) (v : V) :
    ∃ X : F →ₗ[ℂ] F, ∀ i j, inner ℂ (b i) (X (b j)) = inner ℂ (p.pair (b i) (b j)) v := by
  let f (j : Fin (Module.finrank ℂ F)) :=
    ∑ i, (inner ℂ (p.pair (b i) (b j)) v) • b i
  let X : F →ₗ[ℂ] F := ∑ j, (innerₛₗ ℂ (b j)).smulRight (f j)
  refine ⟨X, fun i j => ?_⟩
  have he : X (b j) = f j := by
    simp [X, LinearMap.sum_apply, innerₛₗ_apply_apply, b.inner_eq_ite]
  rw [he]
  simp [f, inner_sum, inner_smul_right, b.inner_eq_ite]

/-- Existence of a Schmidt decomposition follows from diagonalizing the
positive matrix X†X associated to the vector. -/
theorem schmidt (v : V) :
    ∃ (s : Fin (Module.finrank ℂ F) → ℝ) (x y : Fin (Module.finrank ℂ F) → F),
      (∀ i, 0 ≤ s i) ∧ Frame s x ∧ Frame s y ∧ v = p.packet s x y := by
  let b := stdOrthonormalBasis ℂ F
  obtain ⟨X,hX⟩ := p.matrix b v
  let h := X.isSymmetric_adjoint_comp_self
  let y := h.eigenvectorBasis rfl
  let s := fun i => ‖X (y i)‖
  let x := fun i => ((s i : ℂ)⁻¹) • X (y i)
  have hxy (i) : (s i : ℂ) • x i = X (y i) := by
    by_cases hs : s i = 0
    · have hz : X (y i) = 0 := norm_eq_zero.mp hs
      simp [hs, hz]
    exact smul_inv_smul₀ (by exact_mod_cast hs) _
  refine ⟨s, x, y, fun _ => norm_nonneg _, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have ho : inner ℂ (X (y i)) (X (y j)) = 0 := by
      rw [← X.adjoint_inner_right]
      change inner ℂ (y i) ((LinearMap.adjoint X ∘ₗ X) (y j)) = 0
      rw [h.apply_eigenvectorBasis rfl j, inner_smul_right]
      exact mul_eq_zero_of_right _ (y.orthonormal.inner_eq_zero hij)
    simp [x, inner_smul_left, inner_smul_right, ho]
  · intro i hi
    have hs : 0 < s i := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
    rw [show x i = _ from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    exact inv_mul_cancel₀ hi
  · exact fun _ _ hij => y.orthonormal.inner_eq_zero hij
  · exact fun i _ => y.norm_eq_one i
  · apply p.tensors_ext b
    intro i j
    rw [← hX, packet, inner_sum]
    have he := congrArg (fun w => inner ℂ (b i) (X w)) (y.sum_repr (b j))
    dsimp only at he
    rw [← he, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, y.repr_apply_apply, ← hxy k, inner_smul_right, inner_smul_right,
      inner_smul_right (p.pair (b i) (b j)), p.product]
    ring

end Halves
end Squeezing.Ward
