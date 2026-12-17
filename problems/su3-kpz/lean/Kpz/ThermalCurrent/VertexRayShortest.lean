import Kpz.ThermalCurrent.VertexRayRadius

/-!
# Sites whose highest weight is a shortest root

A product-sector highest weight differs from the site highest weight
by a weight of that site. When the latter has a shortest root as
highest weight, every such difference is zero or a shortest root.
The proof uses only the radius bound and root commutators.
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

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


open StringWeight

lemma highest_eq [Nonempty J] (hV : V.cT ≠ 0) (hx : U.HighestColumn μ x)
    (hw : U.HasWeight X η) (hn : X ≠ 0) (hk : ∀ j, U.E j * X = 0) : η = μ := by
  by_contra h
  have ho (Y : One d) (hy : U.Lowered x Y) : Xᴴ * Y = 0 := by
    induction hy with
    | start c =>
      exact hw.orthogonal (η:=μ) (fun a => by
        rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]) h
    | zero => rw [mul_zero]
    | add _ _ ih ik => rw [mul_add,ih,ik,zero_add]
    | smul _ _ ih => rw [mul_smul_comm,ih,smul_zero]
    | lower j _ _ =>
      rw [RootBrackets.F,← mul_assoc,← Matrix.conjTranspose_mul,hk,conjTranspose_zero,zero_mul]
  exact hn (Matrix.conjTranspose_mul_self_eq_zero.mp (ho X (RootBasis.Lowered.all hx hV X)))

lemma difference (H : RootFrame U ρ) (hp : 0 < U.rootWeight j ⬝ᵥ U.rootWeight k) :
    U.rootOrZero (U.rootWeight j - U.rootWeight k) := by
  by_cases he : j = k
  · exact Or.inl (by rw [he,sub_self])
  classical
  have : Nonempty J := ⟨j⟩
  by_contra hn
  have h₁ (i : J) : U.N k i j = 0 := by
    by_contra h
    exact hn (.inr (.inl ⟨i,by rw [RootBasis.weight_add h]; abel⟩))
  have h₂ (i : J) : U.N j i k = 0 := by
    by_contra h
    exact hn (.inr (.inr ⟨i,by rw [RootBasis.weight_add h]; abel⟩))
  have hz : adM (U.F k) (U.E j) = 0 := by
    simp only [RootBrackets.F,U.mixed k j (Ne.symm he),h₁,h₂,Complex.ofReal_zero,zero_smul,
      zero_add,Finset.sum_const_zero]
  have hh := U.norm_identity k j
  rw [hz,ms_zero,zero_sub] at hh
  have hv : 0 < U.values (U.rootWeight k) j := by
    change 0 < U.rootWeight k ⬝ᵥ U.rootWeight j
    rwa [dotProduct_comm]
  exact (mul_pos (ms_pos (H.faithful k)) (mul_pos hv (ms_pos (H.faithful j)))).not_ge
    (hh ▸ mul_nonpos_of_nonneg_of_nonpos H.positive.le (neg_nonpos.mpr (ms_nonneg _)))

lemma back (H : RootFrame U ρ)
    (hw : U.rootOrZero (η + U.rootWeight k))
    (hh : ∀ j, η ⬝ᵥ η ≤ U.rootWeight j ⬝ᵥ U.rootWeight j) : U.rootOrZero η := by
  have : Nonempty J := ⟨k⟩
  rcases hw with hz|⟨j,hj⟩|⟨j,hj⟩
  · exact Or.inr (Or.inr ⟨k,eq_neg_of_add_eq_zero_left hz⟩)
  · have he := eq_sub_of_add_eq hj
    rw [he]
    apply difference H
    have hm := hh j
    rw [he,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm (U.rootWeight k) (U.rootWeight j)] at hm
    linarith [square_positive U k]
  have he := eq_sub_of_add_eq hj
  have hm := hh j
  rw [he,sub_dotProduct,dotProduct_sub,dotProduct_sub,neg_dotProduct,dotProduct_neg,
    neg_neg,neg_dotProduct,dotProduct_neg,
    dotProduct_comm (U.rootWeight k) (U.rootWeight j)] at hm
  have hp : U.values (U.rootWeight j) k < 0 := by
    change U.rootWeight j ⬝ᵥ U.rootWeight k < 0
    linarith [square_positive U k]
  obtain ⟨i,hi⟩ := RootBasis.add_of_negative H.positive (H.faithful j) (H.faithful k) hp
  exact .inr (.inr ⟨i,by rw [he,RootBasis.weight_add hi]; abel⟩)

structure Shortest (U : RootBasis V L J) (μ : L → ℝ) : Prop where
  root : ∃ j, U.rootWeight j = μ
  least : ∀ j, μ ⬝ᵥ μ ≤ U.rootWeight j ⬝ᵥ U.rootWeight j

theorem support (H : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (hs : Shortest U μ) (hw : U.HasWeight X η) (hn : X ≠ 0) : U.rootOrZero η := by
  obtain ⟨j,hj⟩ := hs.root
  have : Nonempty J := ⟨j⟩
  by_contra h
  let S := {ξ | Occurs U ξ ∧ ¬U.rootOrZero ξ}
  have hf : S.Finite := (StringWeight.finite U).subset fun _ hm => hm.1
  obtain ⟨u,hu⟩ := H.chamber
  obtain ⟨ξ,hξ,hmax⟩ := Set.exists_max_image S (u ⬝ᵥ ·) hf ⟨η,⟨X,hw,hn⟩,h⟩
  obtain ⟨Y,hy,hy'⟩ := hξ.1
  have he (k : J) : U.E k * Y = 0 := by
    by_contra h₀
    have h₁ : U.rootOrZero (ξ + U.rootWeight k) := by
      by_contra h₂
      have ht := hmax _ ⟨⟨_,step (U.adjoint_raise k) hy,h₀⟩,h₂⟩
      rw [dotProduct_add] at ht
      exact (lt_add_of_pos_right _ (show 0 < u ⬝ᵥ U.rootWeight k from hu k)).not_ge ht
    exact hξ.2 (back H h₁ (fun i => (radius H hx hy hy').trans (hs.least i)))
  exact hξ.2 (.inr (.inl ⟨j,(highest_eq H.positive.ne' hx hy hy' he).trans hj.symm⟩))

end ShortRoot
end Kpz.ThermalCurrent
