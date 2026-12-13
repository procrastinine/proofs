module

public import Quench.Kubo.TraceCap

/-!
# Absolute summability of source strengths suffices for a joint partition estimate
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y : Matrix I I ℂ} {A B : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

variable [Nonempty I] {R : ℝ} {D : Matrix I I ℂ}

variable {J : Type*} [Fintype J] [Nonempty J] {F : J → Matrix I I ℂ} {g : J → ℝ} {s : ℝ}

theorem BoundedTilt.sum (ha : 0 < A) (hr : 0 ≤ R)
    (h : ∀ j, BoundedTilt A X (F j) R) (hg : s * ∑ j, |g j| ≤ R) :
    BoundedTilt A X (∑ j, g j • F j) s := by
  let W := ∑ j, |g j|
  have hw : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨isSelfAdjoint_sum univ (fun i _ => (h i).1.smul (by rfl : IsSelfAdjoint (g i))),?_⟩
  intro t ht
  rcases hw.eq_or_lt with h₀|h₀
  · have h₁ (j : J) : g j = 0 := abs_eq_zero.mp
      (le_antisymm ((single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _)
        (mem_univ j)).trans h₀.ge) (abs_nonneg _))
    obtain ⟨j⟩ := ‹Nonempty J›
    have h₂ := (h j).2 0 (by simpa using hr)
    simpa [h₁] using h₂
  let p (j : J) := |g j|/W
  let b (j : J) := t*W*(g j/|g j|)
  have h₁ (j : J) : |b j| ≤ R := by
    have h₂ : abs (g j/|g j|) ≤ 1 := by
      by_cases hj : g j = 0
      · simp [hj]
      rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hj)]
    unfold b
    rw [abs_mul,abs_mul,abs_of_pos h₀]
    exact (mul_le_of_le_one_right (by positivity) h₂).trans
      ((mul_le_mul_of_nonneg_right ht hw).trans hg)
  have hp : ∑ j, p j = 1 := by
    simp only [p,← sum_div]
    exact div_self h₀.ne'
  have hh := (traceCap_convex I ha).sum_mem (t := univ) (w := p)
    (z := fun j => X + b j • F j) (fun j _ => div_nonneg (abs_nonneg _) hw)
    hp (fun j _ => (h j).2 _ (h₁ j))
  have he (j : J) : p j * b j = t*g j := by
    by_cases hj : g j = 0
    · simp [p,b,hj]
    have hne := abs_ne_zero.mpr hj
    unfold p b
    field_simp
  simp only [smul_add,sum_add_distrib,← Finset.sum_smul,hp,one_smul,smul_smul,he] at hh
  simp only [Finset.smul_sum,smul_smul]
  exact hh

omit [Nonempty I] in
theorem BoundedTilt.scale (h : BoundedTilt A X Y R) {a : ℝ} (ha : s * |a| ≤ R) :
    BoundedTilt A X (a • Y) s := by
  refine ⟨h.1.smul (by rfl),?_⟩
  intro t ht
  rw [smul_smul]
  exact h.2 _ ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ha))

end Quench.Potts.Kubo
end
