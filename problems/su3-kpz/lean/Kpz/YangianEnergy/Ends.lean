import Kpz.YangianEnergy.OpenCut
import Kpz.ThermalState.DualLocality

/-!
# Expanding an observable supported near both ends

The conditional matrix entries at one site act trivially on that
site. Iterating this elementary observation splits a two-ended
observable into left and right factors. The exponential cost of the
expansion depends on the width of the smaller end only.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

variable {d L : ℕ} [NeZero d] {i j : Fin L} {M : Obs d L}

def entry (i : Fin L) (M : Obs d L) (a b : Fin d) : Obs d L :=
  ∑ c, (siteMU i).E c a * M * (siteMU i).E b c

omit [NeZero d] in
lemma entry_comm (i : Fin L) (M : Obs d L) (a b : Fin d) :
    (siteMU i).Comm (entry i M a b) := by
  intro x y
  let U := siteMU (d := d) i
  have he (c : Fin d) : U.E c a * M * U.E b c * U.E x y =
      if c = x then U.E x a * M * U.E b y else 0 := by
    rw [mul_assoc, U.mul_E]
    split
    · subst c
      rfl
    · rw [mul_zero]
  have hf (c : Fin d) : U.E x y * (U.E c a * M * U.E b c) =
      if y = c then U.E x a * M * U.E b y else 0 := by
    rw [← mul_assoc, ← mul_assoc, U.mul_E]
    split
    · subst c
      rfl
    · rw [zero_mul, zero_mul]
  change (∑ c, U.E c a * M * U.E b c) * U.E x y = U.E x y * ∑ c, U.E c a * M * U.E b c
  simp only [Finset.mul_sum, Finset.sum_mul, he, hf, sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte]

omit [NeZero d] in
lemma entry_away (h : j ≠ i) (hm : (siteMU j).Comm M) (a b : Fin d) :
    (siteMU j).Comm (entry i M a b) := by
  have he : ∀ x y : Fin d, (siteMU j).Comm ((siteMU i).E x y) := fun x y c e =>
    siteMU_commutes h.symm x y c e
  exact (siteMU j).comm_sum _ fun c _ =>
    (siteMU j).comm_mul ((siteMU j).comm_mul (he c a) hm) (he b c)

omit [NeZero d] in
lemma entry_expand (i : Fin L) (M : Obs d L) :
    ∑ a : Fin d, ∑ b : Fin d, (siteMU i).E a b * entry i M a b = M := by
  let U := siteMU (d := d) i
  have he (a b : Fin d) : U.E a b * entry i M a b = U.E a a * M * U.E b b := by
    change U.E a b * (∑ c, U.E c a * M * U.E b c) = _
    rw [Finset.mul_sum, sum_eq_single b]
    · rw [← mul_assoc, ← mul_assoc, U.mul_E, ite_eq_left rfl]
    · intro c _ hc
      rw [← mul_assoc, ← mul_assoc, U.mul_E, ite_eq_right hc.symm, zero_mul, zero_mul]
    · simp
  change ∑ a, ∑ b, U.E a b * entry i M a b = M
  simp only [he, ← Finset.mul_sum, U.sum_E, mul_one, ← Finset.sum_mul, one_mul]

lemma unit_norm (i : Fin L) (a b : Fin d) : ‖(siteMU i).E a b‖ ≤ 1 :=
  (Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le a b)

lemma entry_norm (i : Fin L) (M : Obs d L) (a b : Fin d) : ‖entry i M a b‖ ≤ d * ‖M‖ := by
  have he (c : Fin d) : ‖(siteMU i).E c a * M * (siteMU i).E b c‖ ≤ ‖M‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unit_norm i b c)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_norm i c a))))
  exact (norm_sum_le_of_le _ fun c _ => he c).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Dependence on the k sites immediately to the left of the gap is
removed one site at a time. -/
theorem split_bound (F : Obs d L →ₗ[ℂ] ℂ) {K : ℝ} (hk : 0 ≤ K)
    {p q : ℕ} (hp : p ≤ L)
    (he : ∀ X Y, Before p X → After q Y → ‖F (X * Y)‖ ≤ K * ‖X‖ * ‖Y‖)
    {k : ℕ} (hkp : k ≤ p) {X Y : Obs d L} (hx : Before p X)
    (hy : Avoid (fun i => k ≤ i.val ∧ i.val < q) Y) :
    ‖F (X * Y)‖ ≤ (d:ℝ)^(3*k) * K * ‖X‖ * ‖Y‖ := by
  induction k generalizing X Y with
  | zero =>
    simpa only [mul_zero, pow_zero, one_mul] using he X Y hx
      (fun i hi => hy i ⟨Nat.zero_le _, hi⟩)
  | succ k ih =>
    let i : Fin L := ⟨k, by omega⟩
    have hx' (a b : Fin d) : Before p (X * (siteMU i).E a b) := by
      refine hx.mul ?_
      intro j hj c e
      exact siteMU_commutes (show i ≠ j by intro e; have h : k = j.val := congrArg Fin.val e; omega) a b c e
    have hy' (a b : Fin d) : Avoid (fun j => k ≤ j.val ∧ j.val < q) (entry i Y a b) := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact entry_comm _ _ _ _
      · have hne : j.val ≠ k := by intro e; exact h (Fin.ext e)
        exact entry_away h (hy j (by omega)) _ _
    let C := (d:ℝ)^(3*k) * K
    have hf (a b : Fin d) :
        ‖F (X * ((siteMU i).E a b * entry i Y a b))‖ ≤ C * ‖X‖ * (d * ‖Y‖) := by
      rw [← mul_assoc]
      have h₁ := (norm_mul_le X _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit_norm i a b))
      exact (ih (by omega) (hx' a b) (hy' a b)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) (entry_norm _ _ _ _)
          (norm_nonneg _) (by positivity))
    conv_lhs => rw [← entry_expand i Y]
    simp only [Finset.mul_sum, map_sum]
    refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => hf a b).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, C, Nat.mul_succ, pow_add]
    ring

end Seam

end Kpz.Yangian.Periodic
