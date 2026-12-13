import Kpz.Profile.ScatterGapTest

/-!
# Testing against a commutator on the third site
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma Tensor.mass_add_mul (U V : Tensor ι d) (hw : ‖flatten W‖ ≤ 1) (ρ : ℝ) :
    mass (U + (ρ:ℂ) • (W*V)) ≤ 2*mass U + 2*ρ^2*mass V := by
  have hm : mass (W * V) ≤ mass V := by
    exact (Tensor.left_mass _ _).trans (mul_le_of_le_one_left (mass_nonneg _)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) hw 2))
  refine le_trans ?_ (add_le_add (le_refl (2*mass U))
    (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2*ρ^2)))
  unfold mass
  simp only [Matrix.add_apply, Matrix.smul_apply]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    add_sq (U i j) ((ρ:ℂ) • (W*V) i j)).trans_eq ?_
  simp only [hn_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sum_add_distrib,
    ← mul_sum, mul_assoc]

lemma scattered_bound (Y : Matrix ι ι ℂ)
    (hw : ‖flatten W‖ ≤ 1) (ht : ‖flatten (traceLeft W ρ)‖ ≤ 2*d*L) :
    mass (scattered W ρ Y) ≤
      8*d^3*L^2 * hn Y^2 + 2*ρ^2 * mass (commBlock W Y) := by
  refine (Tensor.mass_add_mul _ _ hw ρ).trans (add_le_add ?_ le_rfl)
  have he := Tensor.left_mass (traceLeft W ρ) (scalar (Fin d) Y)
  rw [Tensor.scalar_mass] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

lemma Covariant.contracted_bound (hx : Covariant S X)
    (hw : ‖flatten W‖ ≤ 1) (ht : ‖flatten (traceLeft W ρ)‖ ≤ 2*d*L) :
    mass (contracted W X ρ) ≤ 8*d^2*L^2 * mass X + 2*ρ^2 * (d * energy W X) := by
  refine (Tensor.mass_add_mul _ _ hw ρ).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (hx.commTrace_energy W) (by positivity)))
  refine (mul_le_mul_of_nonneg_left ((Tensor.left_mass _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 2) (mass_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

lemma Covariant.tested_mass (hx : Covariant S X)
    (hw : ‖flatten W‖ ≤ 1) (ht : ‖flatten (traceLeft W ρ)‖ ≤ 2*d*L) :
    (∑ e, ∑ i, ∑ a, ∑ f, hn (tested W S X ρ a i e f)^2) ≤
      32*d^3*L^2*mass X + 8*d^2*ρ^2*energy W X := by
  have hp : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have h₁ : (∑ e, ∑ i, mass (scattered W ρ (X e i))) ≤
      8*d^3*L^2 * mass X + 2*ρ^2*energy W X := by
    refine (sum_le_sum (fun e _ => sum_le_sum (fun i _ =>
      scattered_bound (X e i) hw ht))).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, hx.commBlock_energy]
    rfl
  have h₂ := hx.contracted_bound hw ht
  have hz : hn (0 : Matrix ι ι ℂ) = 0 := by simp [hn]
  simp only [hx.tested_eq]
  refine (sum_le_sum fun e _ => sum_le_sum fun i _ => sum_le_sum fun a _ =>
    sum_le_sum fun f _ => sub_sq (scattered W ρ (X e i) a f)
      (if e = i then contracted W X ρ a f else 0)).trans ?_
  have hj (e i : Fin d) :
      (∑ a, ∑ f, (2*hn (scattered W ρ (X e i) a f)^2 +
        2*hn (if e=i then contracted W X ρ a f else 0)^2)) =
      2*mass (scattered W ρ (X e i)) + if e=i then 2*mass (contracted W X ρ) else 0 := by
    by_cases h : e=i <;> simp [h,mass,hz,sum_add_distrib,← mul_sum]
  simp only [hj]
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : 0 ≤ ((d:ℝ)^2-1)*ρ^2*energy W X :=
    mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (energy_nonneg _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d : (0:ℝ) ≤ d),he]

end Kpz.Profile.Scatter.Gap
