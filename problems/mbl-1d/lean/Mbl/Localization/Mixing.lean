module

public import Mbl.Localization.FrameBoundary

/-!
# Stability under arbitrary remote changes

A change of the Hamiltonian only through a set of contact sites can
increase an eigenfunction correlator by at most a quantity involving
the old gap, the size of the row changes and the old correlations to
the contact. No simplicity or spacing of the new spectrum is needed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {H : Matrix I I ℝ} {G : Matrix J J 𝕜} {S : Finset I} {Λ κ : ℝ}
    {e : I ↪ J} (U : Modes H) (V : Frame G)

/-- The first moment of mixing about one old eigenvalue is bounded by
the absolute amplitude of the corresponding mode at the contacts. -/
theorem displaced (h : Boundary e H G S Λ) (hh : H.IsHermitian) (hΛ : 0 ≤ Λ) (a c : I) :
    (∑ b, |V.energy b - U.energy a| * ‖cross e U V a b‖ * ‖cross e U V c b‖) ≤
      Λ * U.weight S a := by
  refine (Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (crossing_bound U V h hh a b) (norm_nonneg _)).trans ?_
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Modes.weight, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [← Finset.mul_sum, mul_comm Λ]
    exact mul_le_mul_of_nonneg_left (source_bound U V h hΛ hi c) (abs_nonneg _)

/-- Mixing of distinct old modes is inversely proportional to the
separation of their energies. The numerator depends on both contact
amplitudes and the change in each contact row. -/
theorem mixing (h : Boundary e H G S Λ) (hh : H.IsHermitian) (hΛ : 0 ≤ Λ) (a c : I) :
    |U.energy a - U.energy c| * mix e U V a c ≤ Λ * (U.weight S a + U.weight S c) := by
  rw [mul_add, mix, Finset.mul_sum]
  refine le_trans ?_ (add_le_add (displaced U V h hh hΛ a c) (displaced U V h hh hΛ c a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have he := abs_sub_le (U.energy a) (V.energy b) (U.energy c)
  rw [abs_sub_comm (U.energy a) (V.energy b)] at he
  exact (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ ‖cross e U V a b‖ * ‖cross e U V c b‖)).trans_eq (by ring)

/-- A uniform lower bound on gaps between different old mode labels. -/
def Separated (U : Modes H) (κ : ℝ) : Prop := ∀ a c, a ≠ c → κ ≤ |U.energy a - U.energy c|

theorem mixing_le (h : Boundary e H G S Λ) (hh : H.IsHermitian) (hΛ : 0 ≤ Λ)
    (hκ : 0 < κ) (hg : Separated U κ) (a c : I) :
    mix e U V a c ≤ (if a = c then 1 else 0) + Λ / κ * (U.weight S a + U.weight S c) := by
  by_cases ha : a = c
  · subst c
    rw [mix_self, ite_eq_left rfl]
    exact le_add_of_nonneg_right (by unfold Modes.weight; positivity)
  rw [ite_eq_right ha, zero_add, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hg a c ha) (mix_nonneg e U V a c)).trans
    (mixing U V h hh hΛ a c)

/-- Sum of absolute amplitudes of all old modes at one site. -/
def total (U : Modes H) (i : I) := ∑ a, |U.entry a i|

theorem total_le (i : I) : total U i ≤ Fintype.card I :=
  (Finset.sum_le_sum fun a _ => U.abs_entry_le_one a i).trans_eq (by simp)

theorem overlap_contact (i : I) (S : Finset I) :
    ∑ a, |U.entry a i| * U.weight S a = ∑ j ∈ S, U.overlap i j := by
  simp only [Modes.weight, Modes.overlap, Finset.mul_sum]
  exact Finset.sum_comm

/-- A quantitative extension inequality, uniform in the new system and
in its choice of eigenbasis. Only the old system contributes a level gap. -/
theorem overlap_stability (h : Boundary e H G S Λ) (hh : H.IsHermitian) (hΛ : 0 ≤ Λ)
    (hκ : 0 < κ) (hg : Separated U κ) (i k : I) :
    V.overlap (e i) (e k) ≤ U.overlap i k + Λ / κ *
      ((∑ j ∈ S, U.overlap i j) * total U k + total U i * (∑ j ∈ S, U.overlap k j)) := by
  refine (overlap_expansion e U V i k).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (mixing_le U V h hh hΛ hκ hg a c) (by positivity)).trans_eq ?_
  rw [← overlap_contact U i, ← overlap_contact U k]
  have h1 (a : I) :
      (∑ c, |U.entry a i| * |U.entry c k| *
        ((if a = c then 1 else 0) + Λ / κ * (U.weight S a + U.weight S c))) =
      |U.entry a i| * |U.entry a k| +
        Λ / κ * (|U.entry a i| * U.weight S a * total U k +
          |U.entry a i| * (∑ c, |U.entry c k| * U.weight S c)) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, total, Finset.mul_sum]
    congr 1
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun c _ => by ring) (Finset.sum_congr rfl fun c _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

end Extension

end Mbl.Localization
