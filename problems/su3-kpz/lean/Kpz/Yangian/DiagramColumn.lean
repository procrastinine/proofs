import Kpz.Yangian.DiagramSign
import Kpz.Yangian.DiagramScale
import Kpz.ThermalCurrent.VertexRayTypeC

/-!
# Coordinates of a symplectic fundamental

The scale δ has square one half. A supported node b along the
path contributes δ to the first n−b coordinates of the highest
weight and zero to the others. The positive roots include all
doubled axes and all positive differences.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

namespace ClassicalPath

open Kpz.Yangian.Columns

variable {δ : ℝ} (P : D.ClassicalPath p x n (1/2))
    (A : Axes (directions D p x n δ)) (hδ : 0 < δ) (h₂ : δ^2 = 1/2)

include P

lemma column_ne (h : a₀ < n) : x a₀ ≠ p := by
  intro he
  have h' := P.norm _ h
  rw [he] at h'
  linarith [P.origin]

lemma column_inj (ha : a₀ < n) (hb : b₀ < n) (he : x a₀ = x b₀) : a₀ = b₀ := by
  by_contra h
  have ht := P.symmetric ha hb
  rw [ite_eq_right h,he] at ht
  have hp : 0 < D.node (x b₀) ⬝ᵥ D.node (x b₀) := D.sq_pos _
  split at ht <;> linarith

lemma column_axis [DecidableEq K] (hb : b₀ < n)
    (H : D.HighestWeight (Pi.single (x b₀) 1) v)
    (a : ℕ) (ha : a ≤ n) : axis D p x (1/2) a ⬝ᵥ H.ν = if b₀ < a then 1/2 else 0 := by
  induction a with
  | zero =>
    rw [axis,smul_dotProduct,H.simple_eval,Pi.single_eq_of_ne (P.column_ne hb).symm]
    simp
  | succ a ih =>
    rw [axis,add_dotProduct,ih (by omega),H.simple_eval,P.norm _ ha]
    by_cases he : a = b₀
    · subst a
      rw [Pi.single_eq_same]
      simp
    rw [Pi.single_eq_of_ne (mt (P.column_inj ha hb) he),Nat.cast_zero,zero_mul,add_zero]
    split_ifs <;> first | rfl | omega

include hδ h₂

lemma column_highest [DecidableEq K] (hb : b₀ < n)
    (H : D.HighestWeight (Pi.single (x b₀) 1) v) :
    Axes.chart (directions D p x n δ) H.ν = fundamental (n+1) δ (n-b₀) := by
  funext i
  rw [Axes.chart_apply,directions,h₂,smul_dotProduct,smul_eq_mul,
    P.column_axis hb H _ (Nat.sub_le _ _)]
  simp only [fundamental,Columns.box]
  by_cases h : b₀ < n-i.val
  · rw [ite_eq_left h,ite_eq_left (show i.val < n-b₀ by omega),Nat.cast_one,mul_one,← h₂]
    field_simp
  rw [ite_eq_right h,ite_eq_right (show ¬ i.val < n-b₀ by omega),Nat.cast_zero,mul_zero,mul_zero]

include A

lemma column_frame (fr : RootFrame R ρ) : SymplecticFrame (A.basis R) δ := by
  have ht (a) (ha : a ≤ n) :
      Axes.chart (directions D p x n δ) (axis D p x (1/2) a) = Pi.single (direction n a) δ := by
    have h := chart_axis A hδ a ha
    rwa [h₂] at h
  have hf (a : Fin (n+1)) : direction n (n-a.val) = a :=
    Fin.ext (show n-(n-a.val)=a.val by omega)
  refine ⟨hδ,h₂,?_,?_,?_⟩
  · intro j
    obtain ⟨a,b,ha,hb,he⟩ := (P.positive_decomposition (Or.inr rfl) fr j).resolve_left
      (by norm_num)
    refine ⟨direction n a,direction n b,?_⟩
    rw [A.root]
    rcases he with he|he
    · exact Or.inl (by rw [he,map_add,ht a ha,ht b hb])
    exact Or.inr (by rw [he,map_sub,ht a ha,ht b hb])
  · intro a b hab
    obtain ⟨j,hj⟩ := P.difference fr (a:=n-b.val) (b:=n-a.val)
      (by omega) (Nat.sub_le _ _)
    exact ⟨j,by rw [A.root,hj,map_sub,ht _ (Nat.sub_le _ _),ht _ (Nat.sub_le _ _),hf,hf]⟩
  intro a
  obtain ⟨j,hj⟩ := P.axis_root fr (n-a.val) (Nat.sub_le _ _)
  refine ⟨j,?_⟩
  rw [A.root,hj,map_smul,ht _ (Nat.sub_le _ _),hf,show (1/2:ℝ)⁻¹ = 2 by norm_num,two_smul]

end ClassicalPath

end Kpz.Yangian.SimpleRoots
