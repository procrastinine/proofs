module

public import Quench.Potts.Rectangles.FirstMultiplicity
public import Quench.Potts.Rectangles.ExcitedTrace

/-!
# Recovering the first energy from the excited trace at two temperatures
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {Q : ℕ} [NeZero Q] {n : ℕ} {l : ℝ} {P : Bulk l}
  (D : Calibrated (Fin Q) P) (S : RowSpectrum (Fin Q) n)
  {x₀ x₁ b t K ε : ℝ} {r : ℕ}

/-- First excited energy above the extensive bulk term. -/
def firstRate (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (l : ℝ) (n : ℕ) := (n:ℝ)*((ringFirst C n - n*bulkEnergy C)/velocity l)

namespace Calibrated

include D

theorem scaled_first_le (L : RowLine (Fin Q) (finRotate n))
    (h : 0 < L.gap (ringVacuum (Fin Q) n) l) :
    firstRate (Fin Q) l n ≤ n*L.rate P := by
  have hv := velocity_pos D.ang D.acute
  rw [RowLine.gap,lt_div_iff₀ hv,zero_mul,sub_pos] at h
  rw [firstRate,D.rate_eq]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_right (L.first_le h) _) hv.le)
    (Nat.cast_nonneg _)

theorem scaled_first (hQ : 2 ≤ Q) (hn : 0 < n) :
    ∃ i, 0 < (S.line i).gap (ringVacuum (Fin Q) n) l ∧
      S.scaled P i = firstRate (Fin Q) l n := by
  obtain ⟨hh,i,hi⟩ := S.first_index hQ hn
  refine ⟨i,?_,?_⟩
  · rw [RowLine.gap,hi]
    exact div_pos (sub_pos.mpr hh) (velocity_pos D.ang D.acute)
  rw [RowSpectrum.scaled,D.rate_eq,hi,firstRate]

theorem leading (hQ : 2 ≤ Q) (hn : 0 < n) (x₁ t : ℝ) :
    exp (t*(x₁-firstRate (Fin Q) l n)) ≤ excitedTrace (Fin Q) P x₁ n t := by
  obtain ⟨U⟩ := row_spectrum (Fin Q) n
  obtain ⟨i,hi,he⟩ := D.scaled_first U hQ hn
  rw [D.excited_sum U,← he]
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
  · simp [hi]
  split <;> positivity

theorem doubled (n : ℕ) (x₁ : ℝ) (ht : 0 ≤ t) :
    excitedTrace (Fin Q) P x₁ n (2*t) ≤
      exp (t*(x₁-firstRate (Fin Q) l n)) * excitedTrace (Fin Q) P x₁ n t := by
  obtain ⟨U⟩ := row_spectrum (Fin Q) n
  rw [D.excited_sum U,D.excited_sum U,mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [← exp_add,exp_le_exp,two_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (D.scaled_first_le (U.line i) hi) x₁) ht) le_rfl
  rw [mul_zero]

end Calibrated

end Quench.Potts
end
