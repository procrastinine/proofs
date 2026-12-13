module

public import Mbl.Heisenberg.Preparation.Labels

/-!
# Finite differences of eigenvalues in a common basis
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C U V W : Mat ι} {ε : ℝ}

lemma mixed_change (hv : V ∈ unitary (Mat ι))
    (hw : W ∈ unitary (Mat ι)) (h₁ : ‖U-W‖ ≤ ε) (h₂ : ‖V-W‖ ≤ ε) (A : Mat ι) :
    ‖star U * A * V - coords W A‖ ≤ 2 * ε * ‖A‖ := by
  have ht : star U * A * V - coords W A =
      star (U-W) * A * V + star W * A * (V-W) := by
    rw [coords,star_sub,sub_mul,sub_mul,mul_sub,sub_add_sub_cancel]
  rw [ht]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hv,Matrix.mul_assoc (star W),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hw)]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_star]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))).trans_eq (by ring)

namespace Frame

variable (f : Frame A) (g : Frame B) (w : Frame C)

lemma mixed (i : ι) :
    (star f.U * (A-B) * g.U) i i = ((f.E i-g.E i:ℝ):ℂ) * (star f.U * g.U) i i := by
  rw [mul_sub,sub_mul,f.star_mul,Matrix.mul_assoc,Matrix.mul_assoc (star f.U) B,
    g.mul,← Matrix.mul_assoc (star f.U),Matrix.sub_apply,realDiag,realDiag,
    diagonal_mul,mul_diagonal,mul_comm _ (g.E i:ℂ),Complex.ofReal_sub,sub_mul]

lemma overlap (i : ι) : ‖(star f.U * g.U) i i - 1‖ ≤ ‖g.U-f.U‖ := by
  have h := entry_le_opNorm (star f.U * (g.U-f.U)) i i
  rwa [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem f.unit),mul_sub,
    (Unitary.mem_iff.mp f.unit).1,Matrix.sub_apply,Matrix.one_apply_eq] at h

lemma change_E (h : ‖g.U-f.U‖ ≤ 1/2) (i : ι) :
    |f.E i-g.E i| ≤ 2 * ‖A-B‖ := by
  have ht : 1/2 ≤ ‖(star f.U * g.U) i i‖ := by
    have hh := norm_le_norm_sub_add (1:ℂ) ((star f.U * g.U) i i)
    rw [norm_one,norm_sub_rev] at hh
    linarith [f.overlap g i]
  linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (f.E i-g.E i)),f.cross g i i]

lemma near_U (h₁ : ‖f.U-w.U‖ ≤ ε) (h₂ : ‖g.U-w.U‖ ≤ ε) :
    ‖g.U-f.U‖ ≤ 2*ε := by
  have ht := dist_triangle g.U w.U f.U
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev w.U] at ht
  linarith

/-- Throughout a single choice of eigenvectors, the first-order
term can be evaluated at the same reference matrix for all pairs
of samples. The error scales with the change of the matrix. -/
lemma energy_secant (h₁ : ‖f.U-w.U‖ ≤ ε) (h₂ : ‖g.U-w.U‖ ≤ ε)
    (he : 2*ε ≤ 1/2) (i : ι) :
    ‖((f.E i-g.E i:ℝ):ℂ) - w.slope (A-B) i‖ ≤ 6 * ε * ‖A-B‖ := by
  have h₃ := f.near_U g w h₁ h₂
  have h₄ := f.change_E g (h₃.trans he) i
  have hm := (entry_le_opNorm _ i i).trans (mixed_change g.unit w.unit h₁ h₂ (A-B))
  rw [Matrix.sub_apply,f.mixed] at hm
  let a := ((f.E i-g.E i:ℝ):ℂ)
  let b := (star f.U * g.U) i i
  have ht := dist_triangle a (a*b) (w.slope (A-B) i)
  simp only [dist_eq_norm] at ht
  have hd : ‖a-a*b‖ ≤ 2*‖A-B‖ * (2*ε) := by
    rw [norm_sub_rev,← mul_sub_one,norm_mul]
    exact mul_le_mul ((Complex.norm_real _).le.trans h₄) ((f.overlap g i).trans h₃)
      (norm_nonneg _) (by positivity)
  exact ht.trans ((add_le_add hd hm).trans_eq (by ring))

end Frame

end Spectral

end Mbl.Heisenberg
