module

public import Mbl.Heisenberg.Thermal.ImaginaryBound

/-!
# Relative Gibbs factors

A bounded perturbation V changes the matrix exponential by a product
of two exponentials with opposite signs. Its logarithmic derivative
depends only on the imaginary-time evolution of V. This controls both
the product and its inverse, and also their errors on truncated windows.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Transport NormedSpace

variable {A : Type*} [CStarAlgebra A]

def change (G V : A) (s : ℝ) := exp (s • G) * exp ((-s) • (G+V))
def reverse (G V : A) (s : ℝ) := exp (s • (G+V)) * exp ((-s) • G)

@[simp] lemma change_zero (G V : A) : change G V 0 = 1 := by simp [change]
@[simp] lemma reverse_zero (G V : A) : reverse G V 0 = 1 := by simp [reverse]

private lemma cancel (G : A) (s : ℝ) : exp ((-s) • G) * exp (s • G) = 1 := by
  simpa only [neg_neg] using exp_tilt_cancel G (-s)

@[simp] theorem change_reverse (G V : A) (s : ℝ) : change G V s * reverse G V s = 1 := by
  rw [change, reverse, mul_assoc, ← mul_assoc (exp ((-s) • (G+V))), cancel, one_mul,
    exp_tilt_cancel]

@[simp] theorem reverse_change (G V : A) (s : ℝ) : reverse G V s * change G V s = 1 := by
  rw [change, reverse, mul_assoc, ← mul_assoc (exp ((-s) • G)), cancel, one_mul,
    exp_tilt_cancel]

private lemma exp_neg_derivative (G : A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((-t) • G)) ((-G) * exp ((-s) • G)) s := by
  simp_rw [neg_smul, ← smul_neg]
  exact hasDerivAt_exp_smul_const' _ _

theorem change_derivative (G V : A) (s : ℝ) :
    HasDerivAt (change G V) (-(imag G V s * change G V s)) s := by
  convert (hasDerivAt_exp_smul_const G s).mul (exp_neg_derivative (G+V) s) using 1
  · rfl
  rw [imag, change, mul_assoc _ (exp ((-s) • G)), ← mul_assoc (exp ((-s) • G)), cancel,one_mul]
  simp only [mul_assoc, neg_mul, mul_neg, add_mul, mul_add]
  abel

theorem reverse_derivative (G V : A) (s : ℝ) :
    HasDerivAt (reverse G V) (reverse G V s * imag G V s) s := by
  convert (hasDerivAt_exp_smul_const (G+V) s).mul (exp_neg_derivative G s) using 1
  · rfl
  rw [imag, reverse, mul_assoc _ (exp ((-s) • G)), ← mul_assoc (exp ((-s) • G)),
    ← mul_assoc (exp ((-s) • G)), cancel,one_mul]
  simp only [mul_assoc, neg_mul, mul_neg, add_mul, mul_add]
  abel

private lemma growth {Y D : ℝ → A} {M : ℝ} [Nontrivial A] (hM : 0 ≤ M)
    (h₀ : Y 0 = 1) (h : ∀ t, HasDerivAt Y (D t) t)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖D t‖ ≤ M * ‖Y t‖) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖Y t‖ ≤ Real.exp M := by
  have hc : Continuous Y := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  intro t ht
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
    (K := M) (δ := 1) (ε := 0) hc.continuousOn (fun s _ => (h s).hasDerivWithinAt)
    (by rw [h₀,norm_one]) (fun s hs => by rw [add_zero]; exact hd s ⟨hs.1,hs.2.le⟩) t ht
  rw [gronwallBound_ε0, sub_zero, one_mul] at he
  exact he.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hM ht.2))

variable {G F V : A} {M ε : ℝ} [Nontrivial A]

theorem change_bound (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s‖ ≤ M) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖change G V t‖ ≤ Real.exp M := by
  refine growth hM (change_zero _ _) (change_derivative _ _) ?_
  intro s hs
  rw [norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _))

theorem reverse_bound (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s‖ ≤ M) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖reverse G V t‖ ≤ Real.exp M := by
  refine growth hM (reverse_zero _ _) (reverse_derivative _ _) ?_
  intro s hs
  rw [mul_comm M]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _))

theorem change_distance (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s‖ ≤ M) :
    ‖change G V 1 - 1‖ ≤ M * Real.exp M := by
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hb (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖-(imag G V s * change G V s)‖ ≤ M * Real.exp M := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul (h s hs) (change_bound hM h s hs)
      (norm_nonneg _) hM)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := change G V) (fun s _ => (change_derivative G V s).hasDerivWithinAt)
    hb (Set.left_mem_Icc.mpr zero_le_one) ht
  simpa only [change_zero,sub_zero,norm_one,mul_one] using he

theorem change_error (hM : 0 ≤ M)
    (hG : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s‖ ≤ M)
    (hF : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag F V s‖ ≤ M)
    (he : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s - imag F V s‖ ≤ ε) :
    ‖change G V 1 - change F V 1‖ ≤ (Real.exp M)^3 * ε := by
  let Y (s : ℝ) := reverse G V s * change F V s
  let D (s : ℝ) := reverse G V s * (imag G V s - imag F V s) * change F V s
  have hd (s : ℝ) : HasDerivAt Y (D s) s := by
    convert (reverse_derivative G V s).mul (change_derivative F V s) using 1
    simp only [D, add_mul, mul_add, neg_mul, mul_neg, sub_eq_add_neg, mul_assoc]
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 1 ht)
  have hb (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖D s‖ ≤ Real.exp M * ε * Real.exp M :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (reverse_bound hM hG s hs) (he s hs)
        (norm_nonneg _) (Real.exp_pos _).le)) (change_bound hM hF s hs)
      (norm_nonneg _) (by positivity))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Y) (f' := D) (fun s _ => (hd s).hasDerivWithinAt) hb
    (Set.left_mem_Icc.mpr zero_le_one) ht
  rw [sub_zero,norm_one,mul_one] at h
  have hY : change F V 1 - change G V 1 = change G V 1 * (Y 1-Y 0) := by
    simp only [Y,mul_sub,← mul_assoc,change_reverse,one_mul,change_zero,reverse_zero,mul_one]
  rw [norm_sub_rev,hY]
  exact (norm_mul_le _ _).trans ((mul_le_mul (change_bound hM hG 1 ht) h
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))

end Mbl.Heisenberg.Thermal
