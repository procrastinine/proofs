import Kpz.ThermalCurrent.VertexPath

/-!
# The infinitesimal change of a sweep

The commutator of two gates bounds the cost of moving one generator
past the other. Summing over pairs bounds the error in replacing the
logarithmic derivative of a whole sweep by a sum of generators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable [Nonempty τ]

theorem ad_change {U : Matrix τ τ ℂ} (hu : Uᴴ * U = 1)
    (F D B : Matrix τ τ ℂ) :
    ‖Uᴴ * F * U - adM (Uᴴ * D * U) B‖ ≤
      ‖F - adM D B‖ + 2 * ‖D‖ * ‖adM B U‖ := by
  have hc : Uᴴ * adM D B * U = adM (Uᴴ * D * U) (Uᴴ * B * U) := by
    simp only [ad_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,← Matrix.mul_assoc U Uᴴ,mul_eq_one_comm.mp hu,
      Matrix.one_mul,Matrix.one_mul]
  have he : Uᴴ * F * U - adM (Uᴴ * D * U) B =
      Uᴴ * (F - adM D B) * U + adM (Uᴴ * D * U) (Uᴴ * B * U - B) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hc,map_sub,sub_add_sub_cancel]
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (sandwich_norm hu _)
    ((ad_bound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (sandwich_norm hu D) (by norm_num))
      (sandwich_ad hu B) (norm_nonneg _) (by positivity))))


variable {n : ℕ} {Z : Fin n → Matrix τ τ ℂ} {ε : ℝ} (t : ℝ)

omit [Nonempty τ] in
theorem ad_insert (hc : ∀ i j, i ≠ j → ‖adM (Z j) (Z i)‖ ≤ ε)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    ‖adM (∑ j ∈ S, Z j) (gate (Z i) t)‖ ≤ (S.card:ℝ) * ε := by
  refine (gate_comm _ _ t).trans ?_
  rw [ad_skew,norm_neg,map_sum]
  refine (norm_sum_le_of_le S (n := fun _ => ε) ?_).trans_eq (by simp)
  exact fun j hj => hc j i (by rintro rfl; exact hi hj)

theorem path_derivative (hz : ∀ i, Valid (Z i)) (hε : 0 ≤ ε)
    (hc : ∀ i j, i ≠ j → ‖adM (Z j) (Z i)‖ ≤ ε)
    (S : Finset (Fin n)) (X : Matrix τ τ ℂ) :
    ∃ F, HasDerivAt (fun u => path Z S u X) F t ∧
      ‖F - adM (path Z S t X) (∑ i ∈ S, Z i)‖ ≤ (S.card:ℝ)^2 * ‖X‖ * ε := by
  induction S using Finset.induction_on_min with
  | empty =>
    simp only [path_empty]
    exact ⟨0,hasDerivAt_const t X,by simp⟩
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    obtain ⟨F,hF,hb⟩ := ih
    simp_rw [path_next _ hi]
    refine ⟨_,(hz i).conjugate_derivative hF,?_⟩
    rw [sum_insert hn,map_add,add_sub_add_left_eq_sub]
    refine (ad_change ((hz i).unitary t) F (path Z S t X) (∑ j ∈ S, Z j)).trans ?_
    refine (add_le_add hb (mul_le_mul
      (mul_le_mul_of_nonneg_left (path_bound t hz S X) (by norm_num))
      (ad_insert t hc hn) (norm_nonneg _) (by positivity))).trans ?_
    rw [card_insert_of_notMem hn,Nat.cast_succ]
    nlinarith only [mul_nonneg (norm_nonneg X) hε]

end Kpz.ThermalCurrent.Turn
