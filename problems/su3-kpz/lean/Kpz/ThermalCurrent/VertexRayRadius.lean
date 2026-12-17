import Kpz.ThermalCurrent.VertexRayOrder

/-!
# The highest weight bounds the radius of the weight set

At fixed squared length, maximize a strictly dominant linear functional
over weights of the site. Reflection in any positive root shows that
a maximizer is dominant. Applying the highest-weight bound with that
maximizer as functional then controls the squared length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace StringWeight

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ}


def Occurs (U : RootBasis V L J) (η : L → ℝ) : Prop :=
  ∃ X, U.HasWeight X η ∧ X ≠ 0

lemma finite (U : RootBasis V L J) : Set.Finite {η | Occurs U η} := by
  let T := {η : L → ℝ // Occurs U η}
  let M (a : L) : Module.End ℂ (One d) := LinearMap.mulLeft ℂ (U.H a)
  let S (a : L) := {z : ℂ // (M a).HasEigenvalue z}
  have hf (a : L) : Finite (S a) := (Module.End.finite_hasEigenvalue (M a)).to_subtype
  let f : T → ∀ a, S a := fun t a => ⟨(t.1 a:ℂ),by
    obtain ⟨X,hX,hn⟩ := t.2
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=X)
      ⟨Module.End.mem_eigenspace_iff.mpr (hX a),hn⟩⟩
  have hi : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (funext fun a => Complex.ofReal_injective
      (congrArg Subtype.val (congrFun hij a)))
  exact Finite.of_injective f hi

variable [Nonempty J] (H : RootFrame U ρ) (hx : U.HighestColumn μ x)

include H

lemma dominant_at (ho : Occurs U η) :
    ∃ ξ, Occurs U ξ ∧ ξ ⬝ᵥ ξ = η ⬝ᵥ η ∧ ∀ j, 0 ≤ ξ ⬝ᵥ U.rootWeight j := by
  obtain ⟨u,hu⟩ := H.chamber
  let T := {ξ | Occurs U ξ ∧ ξ ⬝ᵥ ξ = η ⬝ᵥ η}
  have hT : T.Finite := (finite U).subset fun _ h => h.1
  obtain ⟨ξ,hξ,hm⟩ := Set.exists_max_image T (u ⬝ᵥ ·) hT ⟨η,ho,rfl⟩
  refine ⟨ξ,hξ.1,hξ.2,fun j => ?_⟩
  obtain ⟨X,hX,hn⟩ := hξ.1
  obtain ⟨k,hk,Y,hY,hY'⟩ := reflect H j hX hn
  rw [dotProduct_comm (U.rootWeight j) ξ] at hk
  have he : ξ - (k:ℝ) • U.rootWeight j ∈ T := by
    refine ⟨⟨Y,hY',hY⟩,?_⟩
    rw [← hξ.2,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
      dotProduct_sub,dotProduct_smul,dotProduct_comm (U.rootWeight j) ξ]
    simp only [smul_eq_mul]
    linear_combination -(k:ℝ) * hk
  have ht := hm _ he
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at ht
  have hp : 0 < u ⬝ᵥ U.rootWeight j := hu j
  have h₀ : 0 ≤ (k:ℝ) := nonneg_of_mul_nonneg_left (by linarith) hp
  linarith [mul_nonneg h₀ (square_positive U j).le]

include hx

theorem radius (hw : U.HasWeight X η) (hn : X ≠ 0) : η ⬝ᵥ η ≤ μ ⬝ᵥ μ := by
  obtain ⟨ξ,⟨Y,hy,hy'⟩,he,hξ⟩ := dominant_at H ⟨X,hw,hn⟩
  have h := below H.positive.ne' hx hξ hy hy'
  have hh : 0 ≤ (μ-ξ) ⬝ᵥ (μ-ξ) := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm μ ξ] at hh
  linarith

end StringWeight
end Kpz.ThermalCurrent
