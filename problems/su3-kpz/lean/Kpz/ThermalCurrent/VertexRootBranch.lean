import Kpz.ThermalCurrent.VertexRootDetect
import Kpz.ThermalCurrent.VertexPowerBranch

/-!
# Single-factor branching from orthogonal roots

The same restriction argument applies to the original representation
and its dual. In the former case we conjugate the row, so that the
Levi raising equations become right annihilation by lowering operators.
For the dual they are already right annihilation by raising operators.
Thus opposite choices of the direction of each root step give both
multiplicity-one statements.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

open Kpz.ThermalRegister.Casimir

variable {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
    {ρ ω η : L → ℝ} {Γ : LongRoots I L} {a : I → J}
    {X : Matrix (Fin d) Unit ℂ} {Y : Matrix Unit (Fin d) ℂ}


lemma small {M : Submodule ℂ (Matrix Unit (Fin d) ℂ)} (Z : Matrix (Fin d) Unit ℂ)
    (h : ∀ Y ∈ M, Y * Z = 0 → Y = 0) : Module.finrank ℂ M ≤ 1 := by
  let f : M →ₗ[ℂ] Matrix Unit Unit ℂ := (mulRightLinearMap Unit ℂ Z).comp M.subtype
  have hi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact sub_eq_zero.mp (h _ (M.sub_mem i.property j.property)
      (by rw [Matrix.sub_mul]; exact sub_eq_zero.mpr hij))
  simpa [Module.finrank_matrix] using LinearMap.finrank_le_finrank_of_injective hi

lemma nonzero {M : Submodule ℂ (Matrix Unit (Fin d) ℂ)}
    (h : 0 < Module.finrank ℂ M) : ∃ Y ∈ M, Y ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  rw [he,finrank_bot] at h
  exact h.false

private lemma ordinary_eq (hy : Y ∈ R.leviHighest R.H R.E ω η) :
    (∀ δ, ω ⬝ᵥ R.rootWeight δ = 0 → Yᵀᴴ * directionOp R false δ = 0) ∧
    (∀ b, Yᵀᴴ * R.H b = (η b:ℂ) • Yᵀᴴ) := by
  refine ⟨fun δ hδ => ?_,fun b => ?_⟩
  · have he := congrArg Matrix.conjTranspose (congrArg Matrix.transpose (hy.1 δ hδ))
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_zero] at he
    exact he
  have he := congrArg Matrix.conjTranspose (congrArg Matrix.transpose (hy.2 b))
  rwa [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
    Matrix.conjTranspose_mul,R.herm,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal] at he

private lemma dual_eq (hy : Y ∈ PowerPair.DualLevi R ω η) :
    (∀ δ, ω ⬝ᵥ R.rootWeight δ = 0 → Y * directionOp R true δ = 0) ∧
    (∀ b, Y * R.H b = ((-η) b:ℂ) • Y) := by
  refine ⟨fun δ hδ => ?_,fun b => ?_⟩
  · have he := hy.1 δ hδ
    rw [Matrix.transpose_neg,Matrix.transpose_transpose,Matrix.mul_neg,neg_eq_zero] at he
    exact he
  have he := hy.2 b
  rw [Matrix.transpose_neg,Matrix.transpose_transpose,Matrix.mul_neg,neg_eq_iff_eq_neg] at he
  rw [he,Pi.neg_apply,Complex.ofReal_neg,neg_smul]

variable [Fintype I] [Nonempty J]

theorem ordinary (q : Cover R.rootWeight ω Γ false) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X) :
    (∀ η, Module.finrank ℂ (R.leviHighest R.H R.E ω η) ≤ 1) ∧
    (∀ η, 0 < Module.finrank ℂ (R.leviHighest R.H R.E ω η) →
      ∃ y : I → ℕ, (∀ i, y i ≤ s) ∧ η = (s:ℝ) • ω - Γ.lower (fun i => y i)) := by
  constructor
  · intro η
    obtain ⟨Z,hz⟩ := q.one_column h hc hx η
    refine small Zᵀᴴ fun Y hy he => ?_
    obtain ⟨hy₁,hy₂⟩ := ordinary_eq hy
    have hh : Yᵀᴴ * Z = 0 := by
      have hZ : Zᵀᴴᵀᴴ = Z := by ext i j; simp
      have ht := congrArg Matrix.conjTranspose (congrArg Matrix.transpose he)
      rwa [Matrix.transpose_mul,Matrix.transpose_zero,Matrix.conjTranspose_mul,hZ,
        Matrix.conjTranspose_zero] at ht
    simpa using hz _ hy₁ hy₂ hh
  intro η hp
  obtain ⟨Y,hy,hn⟩ := nonzero hp
  obtain ⟨hy₁,hy₂⟩ := ordinary_eq hy
  exact q.label h hc hx hy₁ hy₂ (by simpa using hn)

theorem dual (q : Cover R.rootWeight ω Γ true) (h : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (hx : R.HighestColumn ((s:ℝ) • ω) X) :
    (∀ η, Module.finrank ℂ (PowerPair.DualLevi R ω η) ≤ 1) ∧
    (∀ η, 0 < Module.finrank ℂ (PowerPair.DualLevi R ω η) →
      ∃ y : I → ℕ, (∀ i, y i ≤ s) ∧ η = Γ.lower (fun i => y i) - (s:ℝ) • ω) := by
  constructor
  · intro η
    obtain ⟨Z,hz⟩ := q.one_column h hc hx (-η)
    exact small Z fun Y hy => hz Y (dual_eq hy).1 (dual_eq hy).2
  intro η hp
  obtain ⟨Y,hy,hn⟩ := nonzero hp
  obtain ⟨y,hy',he⟩ := q.label h hc hx (dual_eq hy).1 (dual_eq hy).2 hn
  exact ⟨y,hy',by rw [neg_eq_iff_eq_neg,neg_sub] at he; exact he⟩

end Branching
end Kpz.ThermalCurrent
