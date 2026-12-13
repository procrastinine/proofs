module

public import Mbl.Heisenberg.Preparation.Mesh

/-!
# Lipschitz dependence of the normalized eigenvectors
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {J : Finset ℤ} (h : Size u r J)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {e : ι → ℝ}

include h

lemma cylinder_small (hd : dim ι ≤ u)
    (ha : ‖A‖ ≤ u^(-(2*(corePower r:ℤ))+1)) :
    Small A (u^(-(corePower r:ℤ))) (u^(-3:ℤ)) :=
  h.small hd ha (by have := degree_large r; omega) (by decide)

omit [DecidableEq ι] in
lemma column_derivative (hd : dim ι ≤ u) :
    4 * (dim ι * 4) / u^(-(3*(corePower r:ℤ))) ≤ u^(4*(corePower r:ℤ)) := by
  rw [div_le_iff₀ (h.zpos _),← zpow_add₀ h.pos.ne',
    show (4:ℤ)*corePower r + -(3*(corePower r:ℤ)) = corePower r by omega]
  have hh := h.raise (by linarith [h.big] : 16 ≤ u)
    (by have := degree_large r; omega : (1:ℤ) < corePower r)
  rw [zpow_one] at hh
  linarith

/-- A normalized matrix difference parametrizes a complex line. The
bound on the derivative is uniform even for two arbitrarily close
points inside the same cell. -/
lemma columns_lip (hd : dim ι ≤ u) (he : Collar.Gaps e (u^(-(corePower r:ℤ))))
    (ha : ‖A‖ ≤ u^(-(90*(corePower r:ℤ)))) (hb : ‖B‖ ≤ u^(-(90*(corePower r:ℤ)))) :
    ‖Collar.columns e A-Collar.columns e B‖ ≤ u^(4*(corePower r:ℤ)) * ‖A-B‖ := by
  by_cases heq : A = B
  · subst A
    rw [sub_self,sub_self,norm_zero,mul_zero]
  let d := ‖A-B‖
  have hp : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hz : (d:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hn : ‖(d:ℂ)‖ = d := (complex_norm_real d).trans (abs_of_pos hp)
  let D := (corePower r:ℤ)
  have hD : 100000 ≤ D := by unfold D; have := degree_large r; omega
  have hδ : d ≤ u^(-(3*D)) := (norm_sub_le A B).trans
    (h.add_le ha hb (by unfold D; omega) (by unfold D; omega))
  let F := fun z : ℂ => B + (z/(d:ℂ)) • (A-B)
  have hF : DifferentiableOn ℂ F (ball 0 (u^(-(2*D)))) :=
    by unfold F; fun_prop
  have hs (z : ℂ) (ht : z ∈ ball (0:ℂ) (u^(-(2*D)))) :
      Small (F z) (u^(-(corePower r:ℤ))) (u^(-3:ℤ)) := by
    apply cylinder_small h hd
    rw [mem_ball,dist_zero_right] at ht
    refine (norm_add_le _ _).trans (h.add (hb.trans (h.zle (by have := degree_large r; omega))) ?_)
    rw [norm_smul,norm_div,hn,show ‖A-B‖ = d from rfl,div_mul_cancel₀ _ hp.ne']
    exact ht.le
  let G := fun z => Collar.columns e (F z)
  have hsub : closedBall (0:ℂ) (u^(-(3*D))) ⊆ ball 0 (u^(-(2*D))) :=
    closedBall_subset_ball (h.zlt (by omega))
  have hg : DifferentiableOn ℂ G (closedBall 0 (u^(-(3*D)))) :=
    (Collar.diff_columns isOpen_ball hF he hs).mono hsub
  have hg' : ∀ z ∈ closedBall (0:ℂ) (u^(-(3*D))), ‖G z‖ ≤ dim ι * 4 :=
    fun z ht => Collar.columns_bound (hs z (hsub ht)) he
  have hk := (dslope_max_half (h.zpos _) hg hg'
    (x := 0) (by rw [norm_zero]; exact half_pos (h.zpos _) |>.le)
    (y := (d:ℂ)) (by rw [mem_closedBall,dist_zero_right,hn]; exact hδ)).trans
    (column_derivative h hd)
  have h₁ : G d = Collar.columns e A := by
    unfold G F
    rw [div_self hz,one_smul,add_sub_cancel]
  have h₀ : G 0 = Collar.columns e B := by
    unfold G F
    rw [zero_div,zero_smul,add_zero]
  rw [← h₁,← h₀,← norm_dslope_identity,sub_zero,hn,mul_comm]
  exact mul_le_mul_of_nonneg_right hk hp.le

end CoreProblem

end Rotation

end Mbl.Heisenberg
