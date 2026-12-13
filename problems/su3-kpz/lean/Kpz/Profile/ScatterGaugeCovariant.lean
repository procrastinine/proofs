import Kpz.Profile.ScatterGaugeInsert
import Kpz.Profile.ScatterGaugeSum

/-!
# Removing a common rotation

An infinitesimal common conjugation of all inputs differentiates a
covariant form by conjugation of the output. Jacobi's identity says
that the commutator insertion preserves this property.
-/

noncomputable section
open Finset Function

namespace Kpz.Profile.Gauge

variable {α β ι E : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [DecidableEq α] [Fintype α]

def Covariant (W : Form α E E) : Prop :=
  ∀ (x : α → E) (z : E), W.linearDeriv x (fun i => turn (x i) z) = turn (W x) z

lemma Covariant.sum [Fintype ι] {W : ι → Form α E E} (h : ∀ i, Covariant (W i)) :
    Covariant (∑ i, W i) := by
  intro x z
  simp only [ContinuousMultilinearMap.linearDeriv_apply,sum_apply]
  rw [sum_comm]
  change (∑ i, ∑ j, W i (update x j (turn (x j) z))) = _
  simp_rw [← ContinuousMultilinearMap.linearDeriv_apply]
  simp_rw [fun i => h i x z]
  rw [turn,Finset.sum_mul,Finset.mul_sum,←sum_sub_distrib]
  rfl

lemma Covariant.smul {W : Form α E E} (h : Covariant W) (r : ℝ) : Covariant (r • W) := by
  intro x z
  simp only [ContinuousMultilinearMap.linearDeriv_apply,smul_apply,← Finset.smul_sum]
  rw [turn_smul,← h x z,ContinuousMultilinearMap.linearDeriv_apply]

theorem Covariant.insert {W : Form α E E} (h : Covariant W) (a : α) :
    Covariant (insertTurn a W) := by
  intro x z
  have he (i : α) :
      W (update (shifted a x) i (turn (shifted a x i) z)) =
      insertTurn a W (update x (some i) (turn (x (some i)) z)) +
        if i = a then insertTurn a W (update x none (turn (x none) z)) else 0 := by
    rw [insertTurn_apply,shifted_some]
    by_cases hi : i = a
    · subst i
      rw [ite_eq_left (rfl : a=a),ite_eq_left (rfl : a=a),insertTurn_apply,shifted_none]
      have h₁ : shifted a x a = turn (x (some a)) (x none) := by rw [shifted,update_self]
      rw [h₁,turn_jacobi,W.map_update_add]
    · rw [ite_eq_right hi,ite_eq_right hi,add_zero]
      have h₁ : shifted a x i = x (some i) := by rw [shifted,update_of_ne hi]
      rw [h₁]
  rw [insertTurn_apply,←h,ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousMultilinearMap.linearDeriv_apply,Fintype.sum_option]
  simp_rw [he]
  rw [sum_add_distrib,add_comm]
  simp

/-- All insertions of a single extra spin, with prescribed coefficients. -/
def raised (W : Words α ι E E) (c : ι → ι → ℝ) : Words (Option α) ι E E :=
  fun f => ∑ i, c (f (some i)) (f none) • insertTurn i (W (f ∘ some))

theorem raised_covariant {W : Words α ι E E} (h : ∀ f, Covariant (W f))
    (c : ι → ι → ℝ) (f : Option α → ι) : Covariant (raised W c f) :=
  Covariant.sum fun i => ((h _).insert i).smul _

theorem raised_norm {W : Words α ι E E} {B : ℝ} (hW : ∀ f, ‖W f‖ ≤ B)
    {c : ι → ι → ℝ} (hc : ∀ i j, |c i j| ≤ 1) (f : Option α → ι) :
    ‖raised W c f‖ ≤ Fintype.card α * (2*B) := by
  apply (norm_sum_le _ _).trans
  rw [← card_univ,← nsmul_eq_mul]
  apply sum_le_card_nsmul _ _ _ (fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc _ _)).trans
    ((insertTurn_norm _ _).trans (mul_le_mul_of_nonneg_left (hW _) (by norm_num)))

end Kpz.Profile.Gauge
