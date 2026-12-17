import Kpz.ThermalCorrected.GroupedCell

/-!
# Uniform renewal bounds for selected cuts

Only the length immediately preceding a nonempty prefix decides whether
the prefix ends at a selected cut. Subtracting all excluded final lengths
from the original renewal mass gives the new mass and its error estimate.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

namespace Cell

open Classical in
def marked (m : ℕ) (js : List ℕ) := js.reverse.head?.elim True (fun j => m ≤ j)

variable (L : Law)

open Classical in
def cutMass (m n : ℕ) : ℝ :=
  ∑ js ∈ pieces n, if marked m js then L.product js else 0

lemma cutMass_empty (m : ℕ) : cutMass L m 0 = 1 := by
  simp [cutMass,pieces,marked]

lemma cutMass_nonneg (m n : ℕ) : 0 ≤ cutMass L m n := by
  refine sum_nonneg fun js _ => ?_
  split
  · exact (L.product_pos _).le
  · exact le_rfl

lemma cutMass_le (m n : ℕ) : cutMass L m n ≤ L.u n := by
  rw [← L.product_mass n]
  refine sum_le_sum fun js _ => ?_
  split
  · exact le_rfl
  · exact (L.product_pos _).le

lemma cutMass_step (m n : ℕ) :
    cutMass L m (n+1) = ∑ j ∈ range (n+1), if m ≤ j then L.w j * L.u (n-j) else 0 := by
  classical
  rw [cutMass,← sum_reverse_pieces,sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  rw [← L.product_mass]
  simp only [L.product_reverse, L.product_cons]
  by_cases h : m ≤ j <;> simp [marked,h,Finset.mul_sum]

lemma cutMass_sub (h : m ≤ n+1) :
    cutMass L m (n+1) = L.u (n+1) - ∑ j ∈ range m, L.w j * L.u (n-j) := by
  rw [cutMass_step,L.recurrence,eq_sub_iff_add_eq]
  have he : (range (n+1)).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← he,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j m with h'|h'
  · simp [h',h'.not_ge]
  · simp [h',h'.not_gt]

def intensity (m : ℕ) := L.c * L.survival m

theorem intensity_pos (m : ℕ) : 0 < intensity L m := by
  have he := short_lt L m
  rw [short_one] at he
  exact mul_pos L.cpos (by linarith)

theorem intensity_le (m : ℕ) : intensity L m ≤ L.c := by
  refine mul_le_of_le_one_right L.cpos.le ?_
  rw [Law.survival]
  exact sub_le_self _ (sum_nonneg fun j _ => (L.wpos j).le)

theorem cutMass_error (hn : 0 < n) (hm : m ≤ n) :
    |cutMass L m n - intensity L m| ≤ 2*L.K*L.ρ^(n-m) := by
  cases n with
  | zero => omega
  | succ n =>
    have hr := L.rate
    have hk := L.bound
    let B := L.K*L.ρ^(n+1-m)
    have hB : 0 ≤ B := by unfold B; positivity
    have hd (k : ℕ) (h : n+1-m ≤ k) : |L.u k - L.c| ≤ B :=
      (L.error _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one L.rate.le L.small.le h) L.bound)
    have he : |∑ j ∈ range m, L.w j * (L.u (n-j) - L.c)| ≤ B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ range m, L.w j * B := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul,abs_of_pos (L.wpos _)]
          exact mul_le_mul_of_nonneg_left (hd _ (by have := mem_range.mp hj; omega)) (L.wpos _).le
        _ ≤ B := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left hB (sub_nonneg.mp (L.survival_nonneg m))
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul] at he
    rw [cutMass_sub L hm,intensity,Law.survival,mul_sub,mul_one,
      mul_comm L.c,sub_sub_sub_comm]
    rw [mul_assoc]
    exact (abs_sub ..).trans (by rw [two_mul];exact add_le_add (hd _ (by omega)) he)

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal
