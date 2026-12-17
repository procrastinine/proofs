import Kpz.Yangian.TraceProjection
import Kpz.ThermalCurrent.VertexQuadraticStrict

/-!
# Separating a register by its charges

For a reducible spin representation the ordinary spins need not
generate all register matrices. The argument here uses any collection
of Hermitian charges whose common commutant is scalar.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

def product (A : ι → Mat α) (w : List ι) : Mat α := (w.map A).prod

lemma append (A : ι → Mat α) (w v : List ι) :
    product A (w ++ v) = product A w * product A v := by
  simp only [product,List.map_append,List.prod_append]

private lemma reverse (ha : ∀ i, (A i)ᴴ = A i) (w : List ι) :
    (product A w)ᴴ = product A w.reverse := by
  induction w with
  | nil => simp [product]
  | cons i w ih =>
    rw [List.reverse_cons,append,show product A (i::w) = A i * product A w from rfl,
      conjTranspose_mul,ha,ih]
    simp [product]

/-- Arbitrary matrix indices and no orthogonality requirement on
the generators. -/
theorem separate (ha : ∀ i, (A i)ᴴ = A i)
    (hc : ∀ Z, (∀ i, Commute Z (A i)) → ∃ z : ℂ, Z = z • 1)
    (hx : ∀ w, trace (product A w * X) = 0) : X = 0 := by
  let S := Submodule.span ℂ (Set.range (product A))
  have hs : SelfAdjointSpace S := by
    intro Z hz
    unfold S at hz
    induction hz using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨w,rfl⟩ := he
      rw [reverse ha]
      exact Submodule.subset_span ⟨_,rfl⟩
    | zero => rw [conjTranspose_zero]; exact S.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [conjTranspose_add]; exact S.add_mem h₁ h₂
    | smul _ _ _ h₁ => rw [conjTranspose_smul]; exact S.smul_mem _ h₁
  obtain ⟨P,hP⟩ := hs.projection
  have one : (1 : Mat α) ∈ S := Submodule.subset_span ⟨[],rfl⟩
  have hcP (i : ι) : ∀ M, P (A i * M) = A i * P M := by
    apply hP.left hs
    · intro M hM
      unfold S at hM
      induction hM using Submodule.span_induction with
      | mem _ he =>
        obtain ⟨w,rfl⟩ := he
        exact Submodule.subset_span ⟨i::w,rfl⟩
      | zero => rw [mul_zero]; exact S.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact S.add_mem h₁ h₂
      | smul _ _ _ h₁ => rw [Matrix.mul_smul]; exact S.smul_mem _ h₁
    · intro M hM
      unfold S at hM
      induction hM using Submodule.span_induction with
      | mem _ he =>
        obtain ⟨w,rfl⟩ := he
        exact Submodule.subset_span ⟨w++[i],by rw [append]; simp [product]⟩
      | zero => rw [zero_mul]; exact S.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact S.add_mem h₁ h₂
      | smul _ _ _ h₁ => rw [Matrix.smul_mul]; exact S.smul_mem _ h₁
  let B := fun j k : α => Matrix.of (fun l m : α => P (Matrix.single m j 1) l k)
  have eq (j k : α) : ∃ z : ℂ, B j k = z • 1 := by
    apply hc
    intro i
    ext l m
    have hv : A i * Matrix.single m j 1 =
        ∑ a, A i a m • Matrix.single a j 1 := by
      ext a b
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite]
    have ht := congrFun (congrFun (hcP i (Matrix.single m j 1)) l) k
    rw [hv,map_sum,Matrix.sum_apply] at ht
    simpa only [B,Matrix.of_apply,map_smul,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,mul_comm (A i _ m)] using ht
  choose z hz using eq
  have ht (W : Mat α) : P W = W * Matrix.of z := by
    have hw : W = ∑ i, ∑ j, W i j • Matrix.single i j 1 := by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single W
    ext l k
    conv_lhs => rw [hw]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      show ∀ i j, P (Matrix.single i j 1) l k = B j k l i from fun _ _ => rfl,hz,
      Matrix.one_apply,Matrix.mul_apply,Matrix.of_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]
    simp
  have h₁ := ht 1
  rw [hP.fix hs one,one_mul] at h₁
  have h₂ : Xᴴ ∈ S := by simpa only [ht,← h₁,mul_one] using hP.mem Xᴴ
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  have he : ∀ W ∈ S, trace (W * X) = 0 := by
    intro W hw
    unfold S at hw
    induction hw using Submodule.span_induction with
    | mem _ hm => obtain ⟨w,rfl⟩ := hm; exact hx w
    | zero => rw [zero_mul,trace_zero]
    | add _ _ _ _ h₁ h₂ => rw [add_mul,trace_add,h₁,h₂,zero_add]
    | smul _ _ _ h₁ => rw [Matrix.smul_mul,trace_smul,h₁,smul_zero]
  exact he _ h₂

end Reach
end Kpz.ThermalCurrent
