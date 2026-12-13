module

public import Mbl.Heisenberg.Thermal.Relative

/-!
# Local approximations preserving inverse bounds

We use a relative Gibbs factor at each boundary of a block. Multiplying
two such factors retains localized approximants with a bounded inverse.
In particular, no assumption about the size of the block is necessary.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {M J : ℝ} {X Y : Op Λ} {S T : ℕ → Finset ℤ}

/-- A uniform bound on a matrix and on a left inverse. -/
structure InvertibleBound (M : ℝ) (X : Op Λ) : Prop where
  norm : ‖X‖ ≤ M
  inverse : ∃ U : Op Λ, U * X = 1 ∧ ‖U‖ ≤ M

/-- Local approximants satisfying the same bounds. -/
structure LocalFactor (S : ℕ → Finset ℤ) (M : ℝ) (X : Op Λ) : Prop where
  exact : InvertibleBound M X
  approx : ∀ m : ℕ, ∃ U : Op Λ, Supported (S m) U ∧ InvertibleBound M U ∧
    ‖X-U‖ ≤ M * Real.exp (-(m:ℝ))

theorem InvertibleBound.mul (hX : InvertibleBound M X) (hY : InvertibleBound M Y) :
    InvertibleBound (2 * M^2) (X*Y) := by
  obtain ⟨U,hU,hUn⟩ := hX.inverse
  obtain ⟨V,hV,hVn⟩ := hY.inverse
  have hp := (norm_nonneg _).trans hX.norm
  have hs : M*M ≤ 2 * M^2 := by nlinarith
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul hX.norm hY.norm (norm_nonneg _) hp).trans hs),
    V*U,?_, (norm_mul_le _ _).trans ((mul_le_mul hVn hUn (norm_nonneg _) hp).trans hs)⟩
  rw [mul_assoc, ← mul_assoc U, hU, one_mul, hV]

theorem LocalFactor.mul (hX : LocalFactor S M X) (hY : LocalFactor T M Y) :
    LocalFactor (fun m => S m ∪ T m) (2 * M^2) (X*Y) := by
  refine ⟨hX.exact.mul hY.exact, fun m => ?_⟩
  obtain ⟨U,hU,hUn,hUe⟩ := hX.approx m
  obtain ⟨V,hV,hVn,hVe⟩ := hY.approx m
  have hp := (norm_nonneg _).trans hX.exact.norm
  refine ⟨U*V,(hU.mono Finset.subset_union_left).mul (hV.mono Finset.subset_union_right),
    hUn.mul hVn,?_⟩
  rw [show X*Y-U*V = (X-U)*Y + U*(Y-V) by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hUe hY.exact.norm (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hUn.norm hVe (norm_nonneg _) hp))).trans_eq ?_)
  ring

namespace Interaction

/-- An explicit bound depending only on the local interaction and support. -/
def allowance (J : ℝ) (r : ℕ) := 3 * (J * cost J r)

def factorBound (J : ℝ) (r : ℕ) :=
  1 + Real.exp (allowance J r) + Real.exp (allowance J r)^3 * (J * cost J r)

theorem factorBound_one (hJ : 0 ≤ J) (r : ℕ) : 1 ≤ factorBound J r := by
  unfold factorBound cost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

variable {p : ℤ} {r : ℕ}

private lemma change_invertible (hJ : 0 ≤ J) {G V : Op Λ}
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖imag G V s‖ ≤ allowance J r) :
    InvertibleBound (factorBound J r) (change G V 1) := by
  have hp : 0 ≤ allowance J r := by unfold allowance cost; positivity
  have hu : Real.exp (allowance J r) ≤ factorBound J r := by
    unfold factorBound
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by unfold cost; positivity)
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact ⟨(change_bound hp h 1 ht).trans hu,reverse G V 1, reverse_change _ _ _,
    (reverse_bound hp h 1 ht).trans hu⟩

theorem local_change (F : Interaction Λ J) (hJ : 0 ≤ J)
    (hX : Supported (region p r) X) (hn : ‖X‖ ≤ J) :
    LocalFactor (fun m => region p (r+m)) (factorBound J r)
      (change F.generator X 1) := by
  have hp : 0 ≤ allowance J r := by unfold allowance cost; positivity
  have hc : 0 ≤ cost J r := (Real.exp_pos _).le
  have hs := mul_le_mul_of_nonneg_right hn hc
  have hG (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) :
      ‖imag F.generator X s‖ ≤ 2 * (J * cost J r) :=
    (F.imag_bound hJ hX ht).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hp' := mul_nonneg hJ hc
  have hG' (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) :
      ‖imag F.generator X s‖ ≤ allowance J r := by unfold allowance; linarith [hG s ht]
  refine ⟨change_invertible hJ hG', fun m => ?_⟩
  let G := F.window p (r+m)
  have he (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) :
      ‖imag F.generator X s - imag G X s‖ ≤ J * cost J r * Real.exp (-(m:ℝ)) :=
    (F.imag_locality hJ hX ht m).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
  have hF (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) : ‖imag G X s‖ ≤ allowance J r := by
    have ha := (he s ht).trans
      (mul_le_of_le_one_right hp' (Real.exp_le_one_iff.mpr (by simp)))
    have hd := norm_le_norm_sub_add (imag G X s) (imag F.generator X s)
    rw [norm_sub_rev] at hd
    unfold allowance
    linarith [hG s ht]
  have hsG := F.window_supported p (r+m)
  refine ⟨change G X 1,?_,change_invertible hJ hF,?_⟩
  · rw [change, ← Complex.coe_smul, ← Complex.coe_smul]
    exact (hsG.smul _).exp.mul
      ((hsG.add (hX.mono (region_mono p (Nat.le_add_right _ _)))).smul _).exp
  · refine (change_error hp hG' hF he).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.exp_pos _).le

end Interaction

end Mbl.Heisenberg.Thermal
